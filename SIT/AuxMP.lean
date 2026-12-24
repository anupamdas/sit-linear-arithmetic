import SIT.AuxCanonical
import SIT.AuxTypes
import SIT.AuxCtor
import SIT.ModelBlocks
import SIT.NameFormulas

/-!
# Fixed MP and generalization proofs for the ordinary checker

For MP a certificate gives one antecedent code, and another ensures
that a consequent value is a formula code. The two applications of
provability take place at literal model words, which need not have
standard length. Generalization uses a variable type certificate.
-/
namespace SIT.Aux.Binary
open Semantics Form OrdinaryH Scan UniformB
open Param (Model)
open Patterns (chain)
open Arithmetic (base)

noncomputable def raw (d : Words.Tok) : Form Bool :=
  ex 2 (ex 3 (conj (ctor d).embed (conj (hole false 2) (hole true 3))))

noncomputable def star (a : Form Bool) := all 0 (imp a (provAt checker).embed)
def existsL : Form Bool := ex 0 (hole false 0)
noncomputable def formedR : Form Bool := all 0 (imp (hole true 0) isForm.embed)
noncomputable def nameL : Form Bool :=
  all 0 (imp (hole false 0) (NameFormulas.name 0).embed)

noncomputable def cache : Form Bool := imp (star (hole false 0)) (star (hole true 0))

theorem raw_wf (d : Words.Tok) : (raw d).WF :=
  ⟨(wf_embed _).mpr (ctor_wf _),trivial,trivial⟩

theorem star_wf {a} (h : a.WF) : (star a).WF :=
  ⟨h,(wf_embed _).mpr ⟨trivial,checker.wf⟩⟩

theorem fresh_embed {a : Fm} {i : Nat} (h : a.Fresh i) : (a.embed : Form Bool).Fresh i := by
  unfold embed
  induction a with
  | hole i => cases i
  | all _ _ ih => exact Or.imp_right ih h
  | bd _ _ _ ih => exact ⟨h.1,Or.imp_right ih h.2⟩
  | _ => simp_all [subst,Fresh]

theorem raw_fresh {i : Nat} (d : Words.Tok) (hi : i ≠ 0) : (raw d).Fresh i := by
  by_cases h : i = 2
  · exact Or.inl h
  by_cases g : i = 3
  · exact Or.inr (Or.inl g)
  exact Or.inr (Or.inr ⟨fresh_embed (ctor_fresh d h g hi),h,g⟩)

theorem sat_raw (m : Model) (U : Bool → m.D → Prop) (σ : Val m.D) (d : Words.Tok) :
    sat m.M U σ (raw d) ↔ ∃ a b : m.R.Word, (m.R.word [d] ⋄ a ⋄ b).code = σ 0 ∧
      U false a.code ∧ U true b.code := by
  simp only [raw,sat_ex,sat_conj,sat_embed,sat_ctor,set_self,
    set_other (by decide : 0 ≠ 2), set_other (by decide : 0 ≠ 3),
    set_other (by decide : 2 ≠ 3)]
  constructor
  · rintro ⟨_,_,⟨a,b,rfl,rfl,e⟩,ha,hb⟩
    exact ⟨a,b,e,ha,hb⟩
  · rintro ⟨a,b,e,ha,hb⟩
    exact ⟨_,_,⟨a,b,rfl,rfl,e⟩,ha,hb⟩

theorem cache_raw :
    Provable base (chain [star (raw .imp),existsL,formedR] cache) := by
  refine complete ⟨star_wf (raw_wf _),trivial,⟨trivial,(wf_embed _).mpr isForm_wf⟩,
    star_wf trivial,star_wf trivial⟩ ?_
  intro D nd M hm hi U σ
  let m : Model := ⟨D,M,ringOps hm,hi⟩
  change sat m.M U σ _
  intro major existsA typedB starA b hb
  obtain ⟨a,ha⟩ := (sat_ex m.M U σ 0 _).mp existsA
  obtain ⟨A,ea,hA⟩ := (reads.provAt m _).mp ((sat_embed ..).mp (starA a ha))
  obtain ⟨B,eb,_⟩ := (sat_isForm m _).mp ((sat_embed ..).mp (typedB b hb))
  have pa : U false A.code := by
    change A.code = a at ea
    rw [ea]; exact ha
  have pb : U true B.code := by
    change B.code = b at eb
    rw [eb]; exact hb
  let I := m.R.word [.imp] ⋄ A ⋄ B
  have hI := major I.code ((sat_raw m U _ .imp).mpr ⟨A,B,rfl,pa,pb⟩)
  obtain ⟨J,eJ,hJ⟩ := (reads.provAt m _).mp ((sat_embed ..).mp hI)
  have eq : J = I := RingOps.Word.code_inj m.ind eJ
  rw [eq] at hJ
  exact (sat_embed ..).mpr ((reads.provAt m _).mpr ⟨B,eb,OrdinaryH.mp hJ hA⟩)

theorem gen_raw :
    Provable base (chain [nameL,star (hole true 0)] (star (raw .all))) := by
  refine complete ⟨⟨trivial,(wf_embed _).mpr (NameFormulas.name_wf _)⟩,
    star_wf trivial, star_wf (raw_wf _)⟩ ?_
  intro D nd M hm hi U σ
  let m : Model := ⟨D,M,ringOps hm,hi⟩
  change sat m.M U σ _
  intro names starB c hc
  obtain ⟨v,B,e,hv,hb⟩ := (sat_raw m U _ .all).mp hc
  have hn : v.isName := (NameFormulas.isName_code v).mp
    ((NameFormulas.sat_name m _ _).mp ((sat_embed ..).mp (names v.code hv)))
  obtain ⟨Y,eY,hY⟩ := (reads.provAt m _).mp ((sat_embed ..).mp (starB B.code hb))
  have eq : Y = B := RingOps.Word.code_inj m.ind eY
  rw [eq] at hY
  exact (sat_embed ..).mpr ((reads.provAt m _).mpr ⟨_,e,OrdinaryH.gen hY hn⟩)

noncomputable def wrapped (W : List Nat) (d : Words.Tok) :=
  (fol Bool).prefix W ((raw d).subst (pass W 0))

noncomputable def cachePremises (W : List Nat) : List (Form Bool) :=
  [star (wrapped W .imp),existsL.subst (pass W 0),formedR.subst (pass W 0)]

noncomputable def genPremises (W : List Nat) : List (Form Bool) :=
  [nameL.subst (pass W 0),(star (hole true 0)).subst (pass W 0)]

/-- First build the fixed derivation. The prefix is chosen afterwards
and the raw parent is then replaced by the actual wrapped parent. -/
theorem emit_cache :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ 0 → x ∈ W) → 0 ∉ W →
      ∀ C D, ∃ E, Stable.Rate C D E (cachePremises W) (cache.subst (pass W 0)) := by
  obtain ⟨names,h⟩ := stable_template cache_raw 0
  refine ⟨names,?_⟩
  intro W hw h0 C D
  let d := Stable.modal base Bool
  have k := h W hw
  have pre : Stable base ((star (wrapped W .imp)).imp ((star (raw .imp)).subst (pass W 0))) := by
    unfold star
    rw [Form.subst,Form.subst,subst_embed]
    exact d.allMono (d.pre (Stable.rewrap 0 (raw_wf _) (fun _ hx =>
      raw_fresh _ (fun e => h0 (e ▸ hx)))) _) 0
  have f : Stable base (chain (cachePremises W) (cache.subst (pass W 0))) :=
    d.chain pre k
  exact f.fits.emit C D

theorem emit_gen :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ 0 → x ∈ W) →
      ∀ C D, ∃ E, Stable.Rate C D E (genPremises W) (star (wrapped W .all)) := by
  obtain ⟨names,h⟩ := stable_template gen_raw 0
  refine ⟨names,?_⟩
  intro W hw C D
  let d := Stable.modal base Bool
  have post : Stable base (((star (raw .all)).subst (pass W 0)).imp (star (wrapped W .all))) := by
    unfold star
    rw [Form.subst,Form.subst,subst_embed]
    exact d.allMono (d.pre (Stable.unwrap _ W) _) 0
  have f : Stable base (chain (genPremises W) (star (wrapped W .all))) :=
    d.chain (h W hw) (d.post post _)
  exact f.fits.emit C D

end SIT.Aux.Binary
