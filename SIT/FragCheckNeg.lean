import SIT.FragCheckBinaryLibrary

/-! # Negation templates with the correct change of polarity -/
namespace SIT.FragPositive.Negation
open FragNode Semantics Form FragBuss FragScan FragCheck FragMatrixScan
open Patterns (chain)
open NodeCert (cert cert_wf)
open FragName.Templates (arg arg_wf prev)
open FragTable (Model)
open Binary (F Field Need checked readCert chain_wf chain_sem extract leaf_sub cert_sub post_chain)
open FragScan.Grammar (tallies)
noncomputable section
variable {i : Nat}

def raw : F := ex 2 (conj (ctor1 .neg).body.embed (hole false 2))

theorem raw_wf : raw.WF := ⟨(Aux.wf_embed _).mpr (ctor1 .neg).wf,trivial⟩

private theorem fresh_embed {a : Fm} {j : Nat} (h : a.Fresh j) : (a.embed : F).Fresh j := by
  unfold embed
  induction a with
  | hole i => cases i
  | all _ _ ih => exact Or.imp_right ih h
  | bd _ _ _ ih => exact ⟨h.1,Or.imp_right ih h.2⟩
  | _ => simp_all [subst,Fresh]

theorem raw_fresh {j : Nat} (h : j ≠ 0) : raw.Fresh j := by
  by_cases e : j = 2
  · exact Or.inl e
  exact Or.inr ⟨fresh_embed ((ctor1 .neg).fresh j (by simp [h,e])),e⟩

def Produced (m : Model) (U : Bool → m.D → Prop) (x : m.D) :=
  ∃ a : m.R.Word, (m.R.word [.neg] ⋄ a).code = x ∧ U false a.code

theorem produced_at {D : Type} {R : Ops D} (H : R.Models i) (hi : 1 ≤ i)
    (U : Bool → D → Prop) (σ : Val D) (j : Nat) :
    Aux.sat R.graphs U σ (arg raw j) ↔ Produced (words H hi) U (σ j) := by
  let m := words H hi
  have v (τ : Val D) : Aux.sat R.graphs U τ raw ↔ Produced m U (τ 0) := by
    change Aux.sat m.M U τ raw ↔ _
    simp only [raw,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,(ctor1 .neg).sat m,G1,set_self,
      set_other (by decide : 0 ≠ 2)]
    exact ⟨fun ⟨_,⟨a,rfl,e⟩,h⟩ => ⟨a,e,h⟩,fun ⟨a,e,h⟩ => ⟨_,⟨a,rfl,e⟩,h⟩⟩
  unfold FragName.Templates.arg Logic.atVar
  split
  · next e => rw [e]; exact v σ
  · next e => simp [fol,Aux.sat,Str.atomic,Form.eq,e,v]; rfl

structure Transfer where
  needs : List Field
  result : Field
  valid : ∀ (m : Model) (a : m.R.Word), tallies.form m a →
    (∀ n ∈ needs, n.test m a) → result.test m (m.R.word [.neg] ⋄ a)

def Transfer.inputs (r : Transfer) : List F :=
  checked false :: r.needs.map (fun n => Need.read ⟨false,n⟩)
def Transfer.goal (r : Transfer) : F :=
  cert r.result.graph.body (arg raw)

theorem Transfer.proof (r : Transfer) (hi : 1 ≤ i) :
    FragCalc.Provable (T i).allowed (T i).axioms (chain r.inputs r.goal) := by
  let l := r.needs.map (fun n => Need.read ⟨false,n⟩)
  have inputs (A : F) (h : A ∈ l) : A.WF := by
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp h
    exact cert_wf n.graph.wf (fun _ => trivial)
  have target : r.goal.WF := cert_wf r.result.graph.wf (arg_wf raw_wf)
  refine complete_aux ⟨cert_wf isForm.wf (fun _ => trivial),chain_wf inputs target⟩ ?_
  intro D R H U σ left
  let m := words H hi
  apply chain_sem (l := l)
  intro hs
  apply (sat_cert (m := m) U σ r.result.graph (A := arg raw)
    (p := Produced m U) (fun τ j => produced_at H hi U τ j)).mpr
  have h := (sat_cert (m := m) U σ isForm
    (A := hole false) (p := U false) (fun _ _ => Iff.rfl)).mp left
  obtain ⟨a,ha,fa,ua⟩ := extract h
  have result := r.valid m a fa (by
    intro n hn
    have p := (sat_cert (m := m) U σ n.graph
      (A := hole false) (p := U false) (fun _ _ => Iff.rfl)).mp
      (hs _ (List.mem_map.mpr ⟨n,hn,rfl⟩))
    obtain ⟨w,e,t⟩ := (p.2 _ ha).1
    exact FragWord.Word.code_inj m.ind e ▸ t)
  refine ⟨⟨_,a,rfl,ha⟩,?_⟩
  rintro _ ⟨w,rfl,hw⟩
  rw [ua _ hw]
  refine ⟨⟨_,rfl,result⟩,?_⟩
  rintro _ ⟨y,rfl,hy⟩
  rw [ua _ hy]

def wrapped (W : List Nat) := (fol Bool).prefix W (raw.subst (pass W 0))

def Transfer.assumptions (r : Transfer) (W : List Nat) : List F :=
  readCert W false :: r.needs.map (fun n => Need.slot ⟨false,n⟩ W)

def Transfer.output (r : Transfer) (W : List Nat) :=
  cert r.result.graph.body (arg (wrapped W))

theorem Transfer.wrap (r : Transfer) {W : List Nat} (hw : 0 ∉ W) :
    FragCalc.Stable (T i).allowed (T i).axioms
      (imp (r.goal.subst (pass W 0)) (r.output W)) := by
  have e := FragCalc.Stable.rewrap_context (ι := (T i).allowed) (b := (T i).axioms)
    (W := W) 0 (cert r.result.graph.body (hole false))
    (cert_wf r.result.graph.wf (fun _ => trivial)) (fun _ => raw)
    (fun _ => raw_wf) (fun _ j hj => raw_fresh (fun h => hw (h ▸ hj)))
  rw [leaf_sub,leaf_sub] at e
  rw [Transfer.goal,cert_sub]
  exact (FragCalc.Stable.modal _ _ Bool).eqv_fwd e

theorem Transfer.stable (r : Transfer) (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      FragCalc.Stable (T i).allowed (T i).axioms (chain (r.assumptions W) (r.output W)) := by
  obtain ⟨xs,h⟩ := FragCalc.stable_template (r.proof hi) 0
  refine ⟨xs,?_⟩
  intro W hw cover
  have g := h W cover
  have e (l : List F) : (chain l r.goal).subst (pass W 0) =
      chain (l.map (·.subst (pass W 0))) (r.goal.subst (pass W 0)) := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact congrArg (Form.imp _) ih
  have sub (n : Need) : n.read.subst (pass W 0) = n.slot W := by
    rw [Need.read,leaf_sub]
    rfl
  have u : r.inputs.map (·.subst (pass W 0)) = r.assumptions W := by
    simp only [inputs,assumptions,List.map_cons,Binary.checked_subst,List.map_map,Function.comp_def,sub]
  rw [e,u] at g
  exact (post_chain (i := i) _ (r.wrap (i := i) hw)).mp g

theorem Transfer.rate (r : Transfer) (hi : 1 ≤ i) (hp : (T i).Positive) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∀ C D, ∃ E, FragCalc.Stable.Rate hp C D E (r.assumptions W) (r.output W) := by
  obtain ⟨xs,h⟩ := r.stable hi
  exact ⟨xs,fun W hw cover => ((h W hw cover).fits hp).emit⟩

def form : Transfer := ⟨[],Binary.form,fun _ _ h _ => tallies.form_neg h⟩

def well : Transfer := ⟨[Binary.well],Binary.well,fun _ _ _ h =>
  (WellBounds.tag (by decide : Words.Tok.neg ≠ .bd)).mpr (h Binary.well (by simp))⟩

def absent : Transfer := ⟨[Binary.absent],Binary.absent,fun _ _ h t =>
  h.scan.neg.absent_iff.mpr (t Binary.absent (by simp))⟩

def rank (L : Fm) (k : Nat) (b : Bool) : Transfer :=
  ⟨[Binary.rank L k (!b)],Binary.rank L k b,fun _ _ h t =>
    (Guarded.neg (tallies.form_neg h) h L k b).mpr (t _ (List.mem_singleton_self _))⟩

def matrix (L : Fm) (i : Nat) : Transfer :=
  ⟨[Binary.well,Binary.absent,Binary.rank L i false],Binary.matrix L i,fun _ _ h t =>
    ⟨tallies.form_neg h,(WellBounds.tag (by decide)).mpr (t Binary.well (by simp)),
      h.scan.neg.absent_iff.mpr (t Binary.absent (by simp)),
      (Guarded.neg (tallies.form_neg h) h L i true).mpr (t (Binary.rank L i false) (by simp))⟩⟩

end
end SIT.FragPositive.Negation
