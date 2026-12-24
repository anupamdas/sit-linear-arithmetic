import SIT.FragNodeCert
import SIT.FragCalcNameBlocks

/-!
# Fixed Hilbert templates for generalization and implication caching

Both semantic arguments work in all models at the indicated level.
The letters range over arbitrary subsets of the model. Only a finite
list of variables from the fixed derivations must be covered by the
prefix used in the second step of the substitution lemma.
-/
namespace SIT.FragPositive.Binary
open Semantics Form FragNode FragModal FragBuss FragModal.Replay
open FragName.Templates (prev certified)
open Patterns (chain)
noncomputable section

variable {i : Nat}
abbrev F := Form Bool

def raw (d : Words.Tok) : F :=
  ex 2 (ex 3 (conj (ctor d).body.embed (conj (hole false 2) (hole true 3))))

def star (i : Nat) (A : F) := all 0 (imp A (UniformB.provAt (checker i)).embed)
def checked (j : Bool) := NodeCert.cert isForm.body (hole j)
def cache (i : Nat) := imp (star i (hole false 0)) (star i (hole true 0))

theorem raw_wf (d : Words.Tok) : (raw d).WF :=
  ⟨(Aux.wf_embed _).mpr (ctor d).wf,trivial,trivial⟩

theorem star_wf {a} (h : a.WF) : (star i a).WF :=
  ⟨h,(Aux.wf_embed _).mpr ⟨trivial,(checker i).wf⟩⟩

private theorem fresh_embed {a : Fm} {i : Nat} (h : a.Fresh i) : (a.embed : F).Fresh i := by
  unfold embed
  induction a with
  | hole i => cases i
  | all _ _ ih => exact Or.imp_right ih h
  | bd _ _ _ ih => exact ⟨h.1,Or.imp_right ih h.2⟩
  | _ => simp_all [subst,Fresh]

theorem raw_fresh {k : Nat} (d : Words.Tok) (hk : k ≠ 0) : (raw d).Fresh k := by
  by_cases h : k = 2
  · exact Or.inl h
  by_cases g : k = 3
  · exact Or.inr (Or.inl g)
  exact Or.inr (Or.inr ⟨fresh_embed ((ctor d).fresh _ (by simp [hk,h,g])),h,g⟩)

variable {D : Type} {R : Ops D}

theorem sat_raw (H : R.Models i) (hi : 1 ≤ i) (U : Bool → D → Prop)
    (σ : Val D) (d : Words.Tok) :
    Aux.sat R.graphs U σ (raw d) ↔ ∃ a b : H.ring.Word,
      ((stream H hi).cat (H.ring.word [d]) ((stream H hi).cat a b)).code = σ 0 ∧
      U false a.code ∧ U true b.code := by
  let m := words H hi
  change Aux.sat m.M U σ (raw d) ↔ _
  simp only [raw,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,(ctor d).sat m,G2,set_self,
    set_other (by decide : 0 ≠ 2), set_other (by decide : 0 ≠ 3),
    set_other (by decide : 2 ≠ 3)]
  constructor
  · rintro ⟨_,_,⟨a,b,rfl,rfl,e⟩,ha,hb⟩
    exact ⟨a,b,e,ha,hb⟩
  · rintro ⟨a,b,e,ha,hb⟩
    exact ⟨_,_,⟨a,b,rfl,rfl,e⟩,ha,hb⟩

theorem cache_raw (hi : 1 ≤ i) :
    FragCalc.Provable (T i).allowed (T i).axioms
      (chain [star i (raw .imp),checked false,checked true] (cache i)) := by
  have ch (j) : (checked j).WF := NodeCert.cert_wf isForm.wf (fun _ => trivial)
  refine complete_aux ⟨star_wf (raw_wf _),ch _,ch _,star_wf trivial,star_wf trivial⟩ ?_
  intro D R H U σ major left right starA b hb
  have cert (j : Bool) := sat_cert (m := words H hi) U σ isForm
    (A := hole j) (p := U j) (fun _ _ => Iff.rfl)
  obtain ⟨a,ha⟩ := ((cert false).mp left).1
  obtain ⟨A,ea,hA⟩ := (sat_provAt H hi _).mp ((Aux.sat_embed ..).mp (starA a ha))
  obtain ⟨B,eb,hB⟩ := (((cert true).mp right).2 b hb).1
  have pa : U false A.code := by
    change A.code = a at ea
    rw [ea]; exact ha
  have pb : U true B.code := by rw [eb]; exact hb
  let I := (stream H hi).cat (H.ring.word [.imp]) ((stream H hi).cat A B)
  have hI := major I.code ((sat_raw H hi U _ .imp).mpr ⟨A,B,rfl,pa,pb⟩)
  obtain ⟨J,eJ,hJ⟩ := (sat_provAt H hi _).mp ((Aux.sat_embed ..).mp hI)
  have eq : J = I := FragWord.Word.code_inj (H.ind.weak hi) eJ
  rw [eq] at hJ
  exact (Aux.sat_embed ..).mpr ((sat_provAt H hi _).mpr ⟨B,eb,Proves.mp hJ hA hB⟩)

def generalize (i : Nat) (z : Bool) :=
  imp (FragName.Templates.cert z (hole false)) (imp (star i (hole true 0)) (star i (raw .all)))

theorem gen_raw (hi : 1 ≤ i) (z : Bool) :
    FragCalc.Provable (T i).allowed (T i).axioms (generalize i z) := by
  refine complete_aux ⟨FragName.Templates.cert_wf _ (fun _ => trivial),
    star_wf trivial,star_wf (raw_wf _)⟩ ?_
  intro D R H U σ names starB c hc
  let m := FragCheck.GuardBridge.model H FragU.cleanLength (length_meaning H hi)
  have pos := FragPresentation.pos FragU.cleanLength.wf hi
  obtain ⟨v,B,e,hv,hb⟩ := (sat_raw H hi U _ .all).mp hc
  have certX := (FragName.Templates.sat_cert pos m U z σ (A := hole false) (p := U false)
    (fun _ _ => Iff.rfl)).mp names
  have hn := (FragName.isName_code (m := m) pos v).mp (certX.2 _ hv).1
  obtain ⟨Y,eY,hY⟩ := (sat_provAt H hi _).mp ((Aux.sat_embed ..).mp (starB B.code hb))
  have eq : Y = B := FragWord.Word.code_inj (H.ind.weak hi) eY
  rw [eq] at hY
  exact (Aux.sat_embed ..).mpr ((sat_provAt H hi _).mpr ⟨_,e,hY.gen hn⟩)

end
end SIT.FragPositive.Binary

namespace SIT.FragPositive.Binary
open Semantics Form FragNode FragModal FragBuss FragModal.Replay
open FragName.Templates (prev certified)
open Patterns (chain)
noncomputable section

variable {i : Nat}
def wrapped (W : List Nat) (d : Words.Tok) :=
  (fol Bool).prefix W ((raw d).subst (pass W 0))

def readCert (W : List Nat) (j : Bool) :=
  NodeCert.cert isForm.body ((fol Bool).atVar 0 (prev W j))

theorem checked_subst (W : List Nat) (j : Bool) :
    (checked j).subst (pass W 0) = readCert W j := by
  simp only [checked,NodeCert.cert,conj,ex,Form.eq,subst_embed,subst]
  rfl

def premises (i : Nat) (W : List Nat) :=
  [star i (wrapped W .imp),readCert W false,readCert W true]

def result (i : Nat) (W : List Nat) :=
  imp (star i (prev W false)) (star i (prev W true))

theorem cache_stable (hi : 1 ≤ i) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ 0 → x ∈ W) → 0 ∉ W →
      FragCalc.Stable (T i).allowed (T i).axioms (chain (premises i W) (result i W)) := by
  obtain ⟨names,h⟩ := FragCalc.stable_template (cache_raw hi) 0
  refine ⟨names,?_⟩
  intro W hw h0
  let d := FragCalc.Stable.modal (T i).allowed (T i).axioms Bool
  have k := h W hw
  have pre : FragCalc.Stable (T i).allowed (T i).axioms
      ((star i (wrapped W .imp)).imp ((star i (raw .imp)).subst (pass W 0))) := by
    unfold star
    rw [Form.subst,Form.subst,subst_embed]
    exact d.allMono (d.pre (FragCalc.Stable.rewrap 0 (raw_wf _) (fun _ hx =>
      raw_fresh _ (fun e => h0 (e ▸ hx)))) _) 0
  have post : (cache i).subst (pass W 0) = result i W := by
    simp only [cache,star,subst,subst_embed]
    rfl
  simp only [chain,List.foldr,subst,checked_subst,post] at k
  exact d.chain pre k

def genPrem (i : Nat) (W : List Nat) (z : Bool) :=
  [certified W false z,star i (prev W true)]

private theorem cert_subst (W : List Nat) (z : Bool) :
    (FragName.Templates.cert z (hole false)).subst (pass W 0) = certified W false z := by
  cases z <;> simp only [FragName.Templates.cert,FragName.Templates.zeroTest,conj,ex,
    Form.eq,subst_embed,subst] <;> rfl

theorem star_subst (A : F) (W : List Nat) :
    (star i A).subst (pass W 0) = star i (A.subst (pass W 0)) := by
  rw [star,subst,subst,subst_embed]
  rfl

theorem gen_stable (hi : 1 ≤ i) (z : Bool) :
    ∃ xs : List Nat, ∀ W, (∀ k ∈ xs, k ≠ 0 → k ∈ W) →
      FragCalc.Stable (T i).allowed (T i).axioms (chain (genPrem i W z) (star i (wrapped W .all))) := by
  obtain ⟨xs,g⟩ := FragCalc.stable_template (gen_raw hi z) 0
  refine ⟨xs,?_⟩
  intro W hw
  have h := g W hw
  rw [generalize,subst,cert_subst,subst,star_subst,star_subst] at h
  let M := FragCalc.Stable.modal (T i).allowed (T i).axioms Bool
  have un : FragCalc.Stable (T i).allowed (T i).axioms
      (imp (wrapped W .all) ((raw .all).subst (pass W 0))) := FragCalc.Stable.unwrap _ _
  have finish : FragCalc.Stable (T i).allowed (T i).axioms
      (imp (star i ((raw .all).subst (pass W 0))) (star i (wrapped W .all))) :=
    M.allMono (M.pre un (UniformB.provAt (checker i)).embed) 0
  exact M.chain h (M.post finish (star i (prev W true)))

structure Library (i : Nat) (W : List Nat) : Prop where
  cache : FragCalc.Stable (T i).allowed (T i).axioms (chain (premises i W) (result i W))
  gen : ∀ z, FragCalc.Stable (T i).allowed (T i).axioms (chain (genPrem i W z) (star i (wrapped W .all)))

theorem library (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ k ∈ xs, k ≠ 0 → k ∈ W) → Library i W := by
  obtain ⟨xs,x⟩ := cache_stable hi
  obtain ⟨ys,y⟩ := gen_stable hi false
  obtain ⟨zs,z⟩ := gen_stable hi true
  refine ⟨xs ++ (ys ++ zs),?_⟩
  intro W h0 hw
  refine ⟨x W (fun k hk => hw k (by simp [hk])) h0,?_⟩
  intro b
  cases b
  · exact y W (fun k hk => hw k (by simp [hk]))
  · exact z W (fun k hk => hw k (by simp [hk]))

end
end SIT.FragPositive.Binary
