import SIT.FragCheckBinaryRules
import SIT.FragModalMatches

/-!
# Ordinary type certificates for universal quantification

The variable slot uses its own name certificate. Absence additionally
uses the literal exclusion proof for variable one. Guard rank checks
are a separate operation and are not inferred from the child rank.
-/
namespace SIT.FragPositive.Quantifier
open FragNode FragScan FragMatrixScan FragBuss Semantics Form FragNode.Names
open FragScan.Grammar (tallies)
open FragName.Templates (prev arg certified numeral)
open Binary (Field checked raw wrapped readCert Produced)
open Patterns (chain)
open NodeCert (cert cert_wf)
noncomputable section

inductive Mode where
  | form | well | absent
  deriving DecidableEq

def field : Mode → Field
  | .form => Binary.form
  | .well => Binary.well
  | .absent => Binary.absent

def request : Mode → Pass.Request
  | .form => .form
  | .well => .well
  | .absent => .absent

def extra (k : Mode) : Form Bool :=
  if k = .absent then all 0 (imp (hole false 0) (neg (numeral 1).embed)) else checked true

def inputs (k : Mode) (z : Bool) :=
  [FragName.Templates.cert z (hole false),checked true,
    cert (field k).graph.body (hole true),extra k]

def goal (k : Mode) := cert (field k).graph.body (arg (raw .all))

theorem preserve (k : Mode) (m : FragTable.Model) (x a : m.R.Word)
    (hx : x.isName) (fa : tallies.form m a)
    (ha : (field k).test m a) (ne : k = .absent → x ≠ m.R.word (Words.varWord 1)) :
    (field k).test m (m.R.word [.all] ⋄ x ⋄ a) := by
  cases k with
  | form => exact tallies.form_all hx fa
  | well => exact (WellBounds.tag (by decide)).mpr ((WellBounds.cat_iff (Closed.name hx)).mpr ⟨WellBounds.name hx,ha⟩)
  | absent => exact (Laws.all hx fa.scan).absent_iff.mpr ⟨ne rfl,ha⟩

variable {i : Nat}

theorem proof (hi : 1 ≤ i) (k : Mode) (z : Bool) :
    FragCalc.Provable (T i).allowed (T i).axioms (chain (inputs k z) (goal k)) := by
  have cf : (checked true).WF := cert_wf isForm.wf (fun _ => trivial)
  have ew : (extra k).WF := by
    unfold extra
    split
    · exact ⟨trivial,(Aux.wf_embed _).mpr (Numeral.wf ..)⟩
    · exact cf
  refine complete_aux ⟨FragName.Templates.cert_wf _ (fun _ => trivial),cf,
    cert_wf (field k).graph.wf (fun _ => trivial),ew,
    cert_wf (field k).graph.wf (FragName.Templates.arg_wf (Binary.raw_wf _))⟩ ?_
  intro D R H U σ names child typed test
  let m := words H hi
  let B := bundle H hi
  have state := (FragName.Templates.sat_cert (hp hi) B U z σ (A := hole false)
    (p := U false) (fun _ _ => Iff.rfl)).mp names
  obtain ⟨v,hv⟩ := state.1
  obtain ⟨⟨x,e,hx⟩,_,uniq⟩ := state.2 v hv
  have hX : U false x.code := e.symm ▸ hv
  have ux (u : m.R.Word) (hu : U false u.code) : u = x :=
    FragWord.Word.code_inj m.ind ((uniq _ hu).symm.trans e.symm)
  obtain ⟨a,ha,fa,ua⟩ := Binary.extract ((sat_cert (m := m) U σ isForm
    (A := hole true) (p := U true) (fun _ _ => Iff.rfl)).mp child)
  have typeA := (sat_cert (m := m) U σ (field k).graph (A := hole true)
    (p := U true) (fun _ _ => Iff.rfl)).mp typed
  obtain ⟨a',ea,hA⟩ := (typeA.2 _ ha).1
  cases FragWord.Word.code_inj m.ind ea
  have ne : k = .absent → x ≠ m.R.word (Words.varWord 1) := by
    intro eq bad
    rw [extra,if_pos eq] at test
    apply test x.code hX
    apply (Aux.sat_embed ..).mpr
    apply (m.R.toStandard.num_iff _ _ _).mpr
    rw [set_self,bad,m.R.word_code]
  have out := preserve k m x a hx fa hA ne
  apply (sat_cert (m := m) U σ (field k).graph (A := arg (raw .all))
    (p := Produced m .all U) (fun τ j => Binary.produced_at H hi U τ _ j)).mpr
  refine ⟨⟨_,x,a,rfl,hX,ha⟩,?_⟩
  rintro _ ⟨u,b,rfl,hu,hb⟩
  rw [ux u hu,ua b hb]
  refine ⟨⟨_,rfl,out⟩,?_⟩
  rintro _ ⟨w,c,rfl,hw,hc⟩
  rw [ux w hw,ua c hc]

def assumptions (k : Mode) (z : Bool) (W : List Nat) :=
  [certified W false z,readCert W true,cert (field k).graph.body (arg (prev W true)),
    (extra k).subst (pass W 0)]

def output (k : Mode) (W : List Nat) :=
  cert (field k).graph.body (arg (wrapped W .all))

theorem wrap (k : Mode) {W : List Nat} (hw : 0 ∉ W) :
    FragCalc.Stable (T i).allowed (T i).axioms
      (imp ((goal k).subst (pass W 0)) (output k W)) := by
  have e := FragCalc.Stable.rewrap_context (ι := (T i).allowed) (b := (T i).axioms)
    (W := W) 0 (cert (field k).graph.body (hole false))
    (cert_wf (field k).graph.wf (fun _ => trivial)) (fun _ => raw .all)
    (fun _ => Binary.raw_wf _) (fun _ j hj => Binary.raw_fresh _ (fun h => hw (h ▸ hj)))
  rw [Binary.leaf_sub,Binary.leaf_sub] at e
  rw [goal,Binary.cert_sub]
  exact (FragCalc.Stable.modal _ _ Bool).eqv_fwd e

theorem stable (hi : 1 ≤ i) (k : Mode) (z : Bool) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      FragCalc.Stable (T i).allowed (T i).axioms (chain (assumptions k z W) (output k W)) := by
  obtain ⟨xs,h⟩ := FragCalc.stable_template (proof hi k z) 0
  refine ⟨xs,?_⟩
  intro W hw cover
  have g := h W cover
  have eq : (FragName.Templates.cert z (hole false)).subst (pass W 0) = certified W false z := by
    cases z <;> simp only [FragName.Templates.cert,FragName.Templates.zeroTest,conj,ex,
      Form.eq,subst_embed,subst] <;> rfl
  have et : (cert (field k).graph.body (hole true)).subst (pass W 0) =
      cert (field k).graph.body (arg (prev W true)) := Binary.leaf_sub _ _ _
  simp only [inputs,chain,List.foldr,subst,eq,et,Binary.checked_subst] at g
  exact (Binary.post_chain (i := i) (assumptions k z W) (wrap (i := i) k hw)).mp g

end
end SIT.FragPositive.Quantifier
