import SIT.SharpLengthBits
import SIT.SharpRec
import SIT.FragAdmission

/-!
# Correctness of the original length formula in all level-zero models

Soundness uses a least bad position among the marks of the certificate.
For existence we form the two certificate words by comprehension. The
marks are the values of successive MSPs of the requested length. The
fields of any two distinct marks are disjoint, since the smaller value
is at most half the larger one.
-/
namespace SIT.Sharp
open FragBuss Semantics FragLengthGraph FragDef
variable {D : Type} {R : Ops D} (H : R.Models 0) {m t j k p q : D}

private def Bad (R : Ops D) (m t i : D) : Prop :=
  Bit R m i ∧ ¬ ∀ s, R.le s (R.len m) → ¬ R.le i s →
    (Bit R t (R.add i s) ↔ Bit R i s)

private theorem bad_def : Def3 R (Bad R) := by
  intro Γ m t i hm ht hi
  apply (Bit.definable hm hi).and
  apply Pred.neg
  refine hm.sharpAll (F := fun x s => ¬ R.le (i x) s →
    (Bit R (t x) (R.add (i x) s) ↔ Bit R (i x) s)) ?_
  intro Δ r e v hv
  exact ((hi.lift e).leS hv).neg.imp
    ((Bit.definable (ht.lift e) ((hi.lift e).add hv)).iff (Bit.definable (hi.lift e) hv))

include H

private theorem bad_iff (hp : H.lenOps.Jump j p) (b : Bit R m j) :
    Bad R m t j ↔ ¬ Field H t p j := by
  rw [field_bits H hp]
  constructor
  · rintro ⟨_,n⟩ ⟨_,v⟩
    exact n fun s _ => v s
  · intro n
    refine ⟨b,fun h => n ⟨len_le H _,fun s hs => h s ?_ hs⟩⟩
    exact H.ring.le_of_lt (H.ring.lt_trans hs (bit_lt H b))

private theorem index_unique (hp : H.lenOps.Jump j p) (hq : H.lenOps.Jump k p) : j = k :=
  H.ring.add_cancel (hp.2.symm.trans hq.2)

theorem marked_field (good : Good H m t) (hp : H.lenOps.Jump j p)
    (mark : Mark H m p) : Field H t p j := by
  have b := (mark_bit H hp).mp mark
  apply Classical.byContradiction
  intro bad
  let Γ := base D
  have baseSat : Γ.sat (fun _ => R.zero) () := trivial
  let Γ₂ := Γ.push.push
  have h := Ctx.assign (Ctx.assign baseSat m) t
  have defB : Pred R Γ₂.push (fun s => Bad R s.1.1.2 s.1.2 s.2) :=
    bad_def (((Num.last R Γ).lift Γ.push.ext).lift Γ₂.ext)
      ((Num.last R Γ.push).lift Γ₂.ext) (Num.last R Γ₂)
  obtain ⟨i,_,bi,lo⟩ := least H (Γ := Γ₂) (F := fun s i => Bad R s.1.2 s.2 i) h defB
    (a := m) (H.ring.le_of_lt (bit_lt H b)) ((bad_iff H hp b).mpr bad)
  change Bad R m t i at bi
  obtain ⟨u,_,hu,_⟩ := H.bit_power (H.ring.le_of_lt (bit_lt H bi.1))
  obtain ⟨a,fa,next⟩ := good u (jump_pow H hu) ((mark_bit H hu).mpr bi.1)
  have ha : H.lenOps.Jump a u := by
    rcases next with ⟨rfl,rfl⟩|⟨v,c,hv,lt,mv,fc,l⟩
    · exact H.lenOps.jump_zero
    obtain ⟨k,hk⟩ := pow_jump H hv
    have notbad := lo k ((hk.lt_iff hu).mp lt)
    have fk := Classical.byContradiction (mt (bad_iff H hk ((mark_bit H hk).mp mv)).mpr notbad)
    exact jump_link H l ((fc.unique fk).symm ▸ hk)
  exact (bad_iff H hu bi.1).mp bi ((index_unique H ha hu) ▸ fa)

theorem jump_of_cert (cert : Certificate H j p) : H.lenOps.Jump j p := by
  obtain ⟨m,t,pow,mark,field,good⟩ := cert
  obtain ⟨k,hk⟩ := pow_jump H pow
  exact (field.unique (marked_field H good hk mark)).symm ▸ hk

omit H in
private def Chain (R : Ops D) (j k : D) : Prop :=
  ∃ u, R.le u (R.len j) ∧ R.msp j u = k

omit H in
private theorem chain_def : Def2 R (Chain R) := by
  intro Γ j k hj hk
  refine hj.sharpEx (F := fun x u => R.msp (j x) u = k x) ?_
  intro Δ r e v hv
  exact ((hj.lift e).msp hv).eqS (hk.lift e)

omit H in
private def Payload (R : Ops D) (p j i : D) : Prop :=
  ∃ k, R.le k (R.len p) ∧ Chain R j k ∧
    ∃ s, R.le s (R.len p) ∧ ¬ R.le k s ∧ R.add k s = i ∧ Bit R k s

omit H in
private theorem payload_def : Def3 R (Payload R) := by
  intro Γ p j i hp hj hi
  refine hp.sharpEx (F := fun x k => Chain R (j x) k ∧
    ∃ s, R.le s (R.len (p x)) ∧ ¬ R.le k s ∧ R.add k s = i x ∧ Bit R k s) ?_
  intro Δ r e k hk
  apply (chain_def (hj.lift e) hk).and
  refine (hp.lift e).sharpEx (F := fun x s =>
    ¬ R.le (k x) s ∧ R.add (k x) s = i (r x) ∧ Bit R (k x) s) ?_
  intro Θ l f s hs
  exact ((hk.lift f).leS hs).neg.and ((((hk.lift f).add hs).eqS (hi.lift (e.comp f))).and
    (Bit.definable (hk.lift f) hs))

private theorem chain_bound (hk : Chain R j k) : R.le k j := by
  obtain ⟨u,_,rfl⟩ := hk
  exact msp_le H _ _

private theorem half_bound (x : D) : R.le (R.add (R.half x) (R.half x)) x := by
  rcases (H.half_iff _ x).mp rfl with e|e
  · rw [e]
    exact H.discrete.refl _
  exact (H.discrete.le_iff ..).mpr ⟨_,e⟩

private theorem half_lt (ne : k ≠ R.zero) : ¬ R.le k (R.half k) := by
  intro le
  have e : R.half k = R.zero := by
    apply H.discrete.antisymm _ (H.discrete.least _)
    apply (H.discrete.add_le _ _ (R.half k)).mpr
    rw [H.discrete.zero_add]
    apply H.discrete.trans (half_bound H k) le
  rw [e] at le
  exact ne (H.discrete.antisymm le (H.discrete.least _))

private theorem chain_half (hk : Chain R j k) (ne : k ≠ R.zero) : Chain R j (R.half k) := by
  obtain ⟨u,_,rfl⟩ := hk
  exact ⟨_,H.discrete.discrete (mt (msp_cut H).mpr ne),H.toBasic.msp_succ ..⟩

private theorem chain_space {l : D} (hk : Chain R j k) (hl : Chain R j l) (lt : ¬ R.le l k) :
    R.le (R.add k k) l := by
  obtain ⟨u,_,rfl⟩ := hk
  obtain ⟨v,_,rfl⟩ := hl
  have h : ¬ R.le u v := by
    intro le
    obtain ⟨z,rfl⟩ := (H.discrete.le_iff ..).mp le
    rw [msp_add H] at lt
    exact lt (msp_le H _ _)
  obtain ⟨z,rfl⟩ := (H.discrete.le_iff ..).mp (H.discrete.discrete h)
  rw [msp_add H,H.toBasic.msp_succ]
  apply H.discrete.trans _ (half_bound H _)
  rw [← H.add_eq,← H.add_eq]
  exact H.ring.add_le_add (msp_le H ..) (msp_le H ..)

private theorem payload_iff {s : D} (hp : H.lenOps.Jump j p) (hk : Chain R j k)
    (hs : ¬ R.le k s) : Payload R p j (R.add k s) ↔ Bit R k s := by
  have le : R.le k (R.len p) := H.discrete.trans (chain_bound H hk)
    ((H.discrete.le_iff ..).mpr ⟨_,((jump_succ H).mp hp).2.symm⟩)
  refine ⟨?_,fun b => ⟨k,le,hk,s,H.ring.trans (H.ring.le_of_lt hs) le,hs,rfl,b⟩⟩
  rintro ⟨l,_,hl,u,_,hu,eq,b⟩
  have lt {a b : D} (h : ¬ R.le a b) : ¬ R.le (R.add a a) (R.add a b) := by
    rw [← H.add_eq,← H.add_eq]
    exact (H.ring.add_lt_left ..).mpr h
  have e : l = k := by
    apply H.discrete.antisymm
    · exact Classical.byContradiction fun n => lt hs
        (H.discrete.trans (chain_space H hk hl n) ((H.discrete.le_iff ..).mpr ⟨_,eq⟩))
    · exact Classical.byContradiction fun n => lt hu
        (H.discrete.trans (chain_space H hl hk n) ((H.discrete.le_iff ..).mpr ⟨_,eq.symm⟩))
  subst l
  rw [← H.add_eq,← H.add_eq] at eq
  exact (H.ring.add_left_cancel eq) ▸ b

theorem cert_of_jump (hp : H.lenOps.Jump j p) : Certificate H j p := by
  obtain ⟨m,hm,read⟩ := bitComp1 H (F := Chain R) chain_def j (a := p) (H.discrete.refl _)
  obtain ⟨t,_,readT⟩ := bitComp2 H (F := Payload R) payload_def p j
    (a := R.mul p p) (H.discrete.refl _)
  have marked {k q : D} (hq : H.lenOps.Jump k q) : Mark H m q ↔ Chain R j k := by
    rw [mark_bit H hq]
    by_cases lt : R.le (R.len p) k
    · refine iff_of_false (fun b => bit_lt H b (H.discrete.trans hm lt)) ?_
      rw [((jump_succ H).mp hp).2] at lt
      exact fun c => H.discrete.succ_gt _ (H.discrete.trans lt (chain_bound H c))
    exact read _ lt
  have fits {k : D} (c : Chain R j k) : R.le k (R.len p) :=
    H.discrete.trans (chain_bound H c)
      ((H.discrete.le_iff ..).mpr ⟨_,((jump_succ H).mp hp).2.symm⟩)
  have field {k q : D} (hq : H.lenOps.Jump k q) (c : Chain R j k) : Field H t q k := by
    apply (field_bits H hq).mpr
    refine ⟨len_le H k,fun s hs => ?_⟩
    have lk := chain_bound H c
    have le : R.le (R.add k s) (R.add j j) := by
      rw [← H.add_eq,← H.add_eq]
      exact H.ring.add_le_add lk (H.ring.trans (H.ring.le_of_lt hs) lk)
    have lt : ¬ R.le (R.len (R.mul p p)) (R.add k s) := by
      rw [((jump_succ H).mp (jump_mul H hp hp)).2]
      exact fun h => H.discrete.succ_gt _ (H.discrete.trans h le)
    exact (readT _ lt).trans (payload_iff H hp c hs)
  have root : Chain R j j := ⟨_,H.discrete.least _,H.toBasic.msp_zero j⟩
  refine ⟨m,t,jump_pow H hp,(marked hp).mpr root,field hp root,?_⟩
  intro q pow mark
  obtain ⟨k,hk⟩ := pow_jump H pow
  have c := (marked hk).mp mark
  refine ⟨k,field hk c,?_⟩
  by_cases z : k = R.zero
  · rw [← H.emb_zero] at z
    exact Or.inl ⟨hk.unique (z.symm ▸ H.lenOps.jump_zero),z⟩
  have u := chain_half H c z
  obtain ⟨v,_,hv,_⟩ := H.bit_power (fits u)
  exact Or.inr ⟨v,R.half k,jump_pow H hv,(hv.lt_iff hk).mpr (half_lt H z),
    (marked hv).mpr u,field hv u,link_half H hk hv rfl⟩

theorem cert_iff : Certificate H j p ↔ H.lenOps.Jump j p :=
  ⟨jump_of_cert H,cert_of_jump H⟩

theorem length_sat (σ : Val D) :
    R.graphs.sat σ lengthF ↔ R.len (σ 2) = σ 3 := by
  simp only [lengthF,Str.sat_ex,Str.sat_conj,cert_sat H,cert_iff H]
  simp [Str.sat,Str.atomic,Functional.Ops.graphs,Semantics.set]
  constructor
  · rintro ⟨p,b,l,hp⟩
    have h := (hp.le_iff _).mp l
    rw [Functional.Ops.succ,← H.emb_one,← H.add_eq,← H.add_eq,← H.ring.two_mul,
      H.lenOps.odd,H.ring.lt_succ_iff] at h
    exact H.ring.antisymm ((hp.boundary _).mp b) h
  · intro e
    obtain ⟨p,l,hp,_⟩ := H.bit_power (x := σ 2) (H.ring.refl _)
    rw [← e]
    exact ⟨p,(hp.boundary _).mpr (H.ring.refl _),l,hp⟩

theorem means_length : FragPresentation.Means R lengthF := length_sat H

end SIT.Sharp
