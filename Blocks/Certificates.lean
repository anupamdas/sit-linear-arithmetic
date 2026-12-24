import Blocks.Transfers

/-!
# Verification of arbitrary supplied length certificates

The universal check on marks quantifies over the substructure only.
Every marked ambient power belongs to the substructure, so the check
nevertheless implies the ambient universal condition. No postulated
induction principle in the substructure is used.
-/
namespace Blocks.Domain
open SIT SIT.Semantics SIT.FragBuss SIT.FragLengthGraph SIT.Sharp Blocks.Geometric

variable {D : Type} {R : Ops D} (U : Domain R) (H : R.Models 0)

theorem valid (m t : U.El) : Valid U.ops m t ↔ Good H m.val t.val := by
  constructor
  · intro test p pow mark
    let u : U.El := ⟨p,U.marked_power H m.2 pow mark⟩
    obtain ⟨a,f,h⟩ := test u ((U.power H u).mpr pow) ((U.marked H m u pow).mpr mark)
    refine ⟨a.val,(U.field H t u a pow).mp f,?_⟩
    rcases h with ⟨hp,ha⟩|⟨v,b,hv,lt,mv,fb,l⟩
    · exact .inl ⟨(congrArg Subtype.val hp).trans H.emb_one.symm,
                  (congrArg Subtype.val ha).trans H.emb_zero.symm⟩
    · have e := (U.power H v).mp hv
      exact .inr ⟨v.val,b.val,e,lt,(U.marked H m v e).mp mv,(U.field H t v b e).mp fb,
        (U.link H u a v b).mp l⟩
  · intro test p pw mark
    have pow := (U.power H p).mp pw
    obtain ⟨a,f,h⟩ := test _ pow ((U.marked H m p pow).mp mark)
    let u : U.El := ⟨a,U.field_mem H t.2 p.2 pow f⟩
    refine ⟨u,(U.field H t p u pow).mpr f,?_⟩
    rcases h with ⟨hp,ha⟩|⟨q,b,hq,lt,mq,fb,l⟩
    · exact .inl ⟨Subtype.ext (hp.trans H.emb_one),Subtype.ext (ha.trans H.emb_zero)⟩
    · let v : U.El := ⟨q,U.marked_power H m.2 hq mq⟩
      let w : U.El := ⟨b,U.field_mem H t.2 v.2 hq fb⟩
      exact .inr ⟨v,w,(U.power H v).mpr hq,lt,(U.marked H m v hq).mpr mq,
        (U.field H t v w hq).mpr fb,(U.link H p u v w).mpr l⟩

theorem evidence (j p : U.El) : Evidence U.ops j p ↔
    ∃ m t, U.mem m ∧ U.mem t ∧ H.ring.Pow p.val ∧ Mark H m p.val ∧
      Field H t p.val j.val ∧ Good H m t := by
  constructor
  · rintro ⟨m,t,pw,mk,f,g⟩
    have hp := (U.power H p).mp pw
    exact ⟨m.val,t.val,m.2,t.2,hp,(U.marked H m p hp).mp mk,
      (U.field H t p j hp).mp f,(U.valid H m t).mp g⟩
  · rintro ⟨m,t,hm,ht,hp,mk,f,g⟩
    exact ⟨⟨m,hm⟩,⟨t,ht⟩,(U.power H p).mpr hp,(U.marked H _ p hp).mpr mk,
      (U.field H _ p j hp).mpr f,(U.valid H _ _).mpr g⟩

include H in
theorem unique (j p : U.El) (h : Evidence U.ops j p) :
    H.lenOps.Jump j.val p.val := by
  obtain ⟨m,t,_,_,e⟩ := (U.evidence H j p).mp h
  exact jump_of_cert H ⟨m,t,e⟩

include H in
theorem sound_length (σ : Val U.El) (ok : U.ops.graphs.sat σ lengthF) :
    U.ops.len (σ 2) = σ 3 := by
  obtain ⟨p,b,l,hp⟩ := (spec_read (U.basic H.toBasic) σ).mp ok
  have j := U.unique H _ _ hp
  have h := (j.le_iff _).mp (show R.le p.val (R.succ (R.add (σ 2).val (σ 2).val)) from l)
  rw [Functional.Ops.succ,← H.emb_one,← H.add_eq,← H.add_eq,← H.ring.two_mul,
      H.lenOps.odd,H.ring.lt_succ_iff] at h
  exact Subtype.ext (H.ring.antisymm ((j.boundary _).mp b) h)

/-- This is the remaining existence direction, expressed before taking
a particular tape construction. -/
theorem means (available : ∀ x : U.El, ∀ p, H.lenOps.Jump (R.len x.val) p →
    ∃ m t, U.mem m ∧ U.mem t ∧ H.ring.Pow p ∧ Mark H m p ∧
      Field H t p (R.len x.val) ∧ Good H m t) :
    FragPresentation.Means U.ops lengthF := by
  intro σ
  refine ⟨U.sound_length H σ,?_⟩
  intro eq
  obtain ⟨p,l,hp,_⟩ := H.bit_power (x := (σ 2).val) (H.discrete.refl _)
  let u : U.El := ⟨p,U.has_jump H hp l (U.succ (U.add (σ 2).2 (σ 2).2))⟩
  apply (spec_read (U.basic H.toBasic) σ).mpr
  refine ⟨u,(hp.boundary _).mpr (H.ring.refl _),l,?_⟩
  rw [← eq]
  exact (U.evidence H _ _).mpr (available _ _ hp)

end Blocks.Domain

