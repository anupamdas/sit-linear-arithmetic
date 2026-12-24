import SIT.SharpProvAt
import SIT.SharpNodeCert
import SIT.SharpNameProof
import SIT.SharpLiteral

/-!
# Fixed Hilbert templates for generalization and implication caching

Both semantic arguments work in all models at level zero.
The letters range over arbitrary subsets of the model. Only a finite
list of variables from the fixed derivations must be covered by the
prefix used in the second step of the substitution lemma.
-/
namespace SIT.Sharp.Binary
open Semantics Form Node Ordinary
open FragName.Templates (prev certified)
open Patterns (chain)
noncomputable section

abbrev F := Form Bool

def raw (d : Words.Tok) : F :=
  ex 2 (ex 3 (conj (ctor d).body.embed (conj (hole false 2) (hole true 3))))

def star (A : F) := all 0 (imp A (UniformB.provAt checker).embed)
def checked (j : Bool) := NodeCert.cert isForm.body (hole j)
def cache := imp (star (hole false 0)) (star (hole true 0))

theorem raw_wf (d : Words.Tok) : (raw d).WF :=
  ⟨(Aux.wf_embed _).mpr (ctor d).wf,trivial,trivial⟩

theorem star_wf {a} (h : a.WF) : (star a).WF :=
  ⟨h,(Aux.wf_embed _).mpr ⟨trivial,checker.wf⟩⟩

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


theorem sat_raw (m : World) (U : Bool → m.D → Prop)
    (σ : Val m.D) (d : Words.Tok) :
    Aux.sat m.M U σ (raw d) ↔ ∃ a b : m.R.Word,
      (m.R.word [d] ⋄ a ⋄ b).code = σ 0 ∧
      U false a.code ∧ U true b.code := by
  change Aux.sat m.M U σ (raw d) ↔ _
  simp only [raw,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,(ctor d).sat m,G2,set_self,
    set_other (by decide : 0 ≠ 2), set_other (by decide : 0 ≠ 3),
    set_other (by decide : 2 ≠ 3)]
  constructor
  · rintro ⟨_,_,⟨a,b,rfl,rfl,e⟩,ha,hb⟩
    exact ⟨a,b,e,ha,hb⟩
  · rintro ⟨a,b,e,ha,hb⟩
    exact ⟨_,_,⟨a,b,rfl,rfl,e⟩,ha,hb⟩

theorem cache_raw :
    FragCalc.Provable T0.allowed T0.axioms
      (chain [star (raw .imp),checked false,checked true] cache) := by
  have ch (j) : (checked j).WF := NodeCert.cert_wf isForm.wf (fun _ => trivial)
  refine complete_aux ⟨star_wf (raw_wf _),ch _,ch _,star_wf trivial,star_wf trivial⟩ ?_
  intro m U σ major left right starA b hb
  have cert (j : Bool) := sat_cert (m := m) U σ isForm
    (A := hole j) (p := U j) (fun _ _ => Iff.rfl)
  obtain ⟨a,ha⟩ := ((cert false).mp left).1
  obtain ⟨A,ea,hA⟩ := (sat_provAt m _).mp ((Aux.sat_embed ..).mp (starA a ha))
  obtain ⟨B,eb,hB⟩ := (((cert true).mp right).2 b hb).1
  have pa : U false A.code := by
    change A.code = a at ea
    rw [ea]; exact ha
  have pb : U true B.code := by rw [eb]; exact hb
  let I := m.R.word [.imp] ⋄ A ⋄ B
  have hI := major I.code ((sat_raw m U _ .imp).mpr ⟨A,B,rfl,pa,pb⟩)
  obtain ⟨J,eJ,hJ⟩ := (sat_provAt m _).mp ((Aux.sat_embed ..).mp hI)
  have eq : J = I := FragWord.Word.code_inj m.ind eJ
  rw [eq] at hJ
  exact (Aux.sat_embed ..).mpr ((sat_provAt m _).mpr ⟨B,eb,Proves.mp hJ hA hB⟩)

def generalize (z : Bool) :=
  imp (FragName.Templates.cert z (hole false)) (imp (star (hole true 0)) (star (raw .all)))

theorem gen_raw (z : Bool) :
    FragCalc.Provable T0.allowed T0.axioms (generalize z) := by
  refine complete_aux ⟨FragName.Templates.cert_wf _ (fun _ => trivial),
    star_wf trivial,star_wf (raw_wf _)⟩ ?_
  intro m U σ names starB c hc
  obtain ⟨v,B,e,hv,hb⟩ := (sat_raw m U _ .all).mp hc
  have certX := (NameProof.sat_cert m.target U z σ (A := hole false) (p := U false)
    (fun _ _ => Iff.rfl)).mp names
  have hn := (NameProof.isName_code (m := m.target) v).mp (certX.2 _ hv).1
  obtain ⟨Y,eY,hY⟩ := (sat_provAt m _).mp ((Aux.sat_embed ..).mp (starB B.code hb))
  have eq : Y = B := FragWord.Word.code_inj m.ind eY
  rw [eq] at hY
  exact (Aux.sat_embed ..).mpr ((sat_provAt m _).mpr ⟨_,e,hY.gen hn⟩)

end
end SIT.Sharp.Binary

namespace SIT.Sharp.Binary
open Semantics Form Node Ordinary
open FragName.Templates (prev certified)
open Patterns (chain)
noncomputable section

def wrapped (W : List Nat) (d : Words.Tok) :=
  (fol Bool).prefix W ((raw d).subst (SIT.pass W 0))

def readCert (W : List Nat) (j : Bool) :=
  NodeCert.cert isForm.body ((fol Bool).atVar 0 (prev W j))

theorem checked_subst (W : List Nat) (j : Bool) :
    (checked j).subst (SIT.pass W 0) = readCert W j := by
  simp only [checked,NodeCert.cert,conj,ex,Form.eq,subst_embed,subst]
  rfl

def premises (W : List Nat) :=
  [star (wrapped W .imp),readCert W false,readCert W true]

def result (W : List Nat) :=
  imp (star (prev W false)) (star (prev W true))

theorem cache_stable :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ 0 → x ∈ W) → 0 ∉ W →
      FragCalc.Stable T0.allowed T0.axioms (chain (premises W) (result W)) := by
  obtain ⟨names,h⟩ := FragCalc.stable_template (cache_raw) 0
  refine ⟨names,?_⟩
  intro W hw h0
  let d := FragCalc.Stable.modal T0.allowed T0.axioms Bool
  have k := h W hw
  have pre : FragCalc.Stable T0.allowed T0.axioms
      ((star (wrapped W .imp)).imp ((star (raw .imp)).subst (SIT.pass W 0))) := by
    unfold star
    rw [Form.subst,Form.subst,subst_embed]
    exact d.allMono (d.pre (FragCalc.Stable.rewrap 0 (raw_wf _) (fun _ hx =>
      raw_fresh _ (fun e => h0 (e ▸ hx)))) _) 0
  have post : cache.subst (SIT.pass W 0) = result W := by
    simp only [cache,star,subst,subst_embed]
    rfl
  simp only [chain,List.foldr,subst,checked_subst,post] at k
  exact d.chain pre k

def genPrem (W : List Nat) (z : Bool) :=
  [certified W false z,star (prev W true)]

private theorem cert_subst (W : List Nat) (z : Bool) :
    (FragName.Templates.cert z (hole false)).subst (SIT.pass W 0) = certified W false z := by
  cases z <;> simp only [FragName.Templates.cert,FragName.Templates.zeroTest,conj,ex,
    Form.eq,subst_embed,subst] <;> rfl

theorem star_subst (A : F) (W : List Nat) :
    (star A).subst (SIT.pass W 0) = star (A.subst (SIT.pass W 0)) := by
  rw [star,subst,subst,subst_embed]
  rfl

theorem gen_stable (z : Bool) :
    ∃ xs : List Nat, ∀ W, (∀ k ∈ xs, k ≠ 0 → k ∈ W) →
      FragCalc.Stable T0.allowed T0.axioms (chain (genPrem W z) (star (wrapped W .all))) := by
  obtain ⟨xs,g⟩ := FragCalc.stable_template (gen_raw z) 0
  refine ⟨xs,?_⟩
  intro W hw
  have h := g W hw
  rw [generalize,subst,cert_subst,subst,star_subst,star_subst] at h
  let M := FragCalc.Stable.modal T0.allowed T0.axioms Bool
  have un : FragCalc.Stable T0.allowed T0.axioms
      (imp (wrapped W .all) ((raw .all).subst (SIT.pass W 0))) := FragCalc.Stable.unwrap _ _
  have finish : FragCalc.Stable T0.allowed T0.axioms
      (imp (star ((raw .all).subst (SIT.pass W 0))) (star (wrapped W .all))) :=
    M.allMono (M.pre un (UniformB.provAt checker).embed) 0
  exact M.chain h (M.post finish (star (prev W true)))

structure Library (W : List Nat) : Prop where
  cache : FragCalc.Stable T0.allowed T0.axioms (chain (premises W) (result W))
  gen : ∀ z, FragCalc.Stable T0.allowed T0.axioms (chain (genPrem W z) (star (wrapped W .all)))

theorem library :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ k ∈ xs, k ≠ 0 → k ∈ W) → Library W := by
  obtain ⟨xs,x⟩ := cache_stable
  obtain ⟨ys,y⟩ := gen_stable false
  obtain ⟨zs,z⟩ := gen_stable true
  refine ⟨xs ++ (ys ++ zs),?_⟩
  intro W h0 hw
  refine ⟨x W (fun k hk => hw k (by simp [hk])) h0,?_⟩
  intro b
  cases b
  · exact y W (fun k hk => hw k (by simp [hk]))
  · exact z W (fun k hk => hw k (by simp [hk]))

end
end SIT.Sharp.Binary
