import SIT.FragModalBinary
import SIT.FragCalcModelBlocks

/-!
# Fixed binary constructor certificate rules

A rule lists the required child certificates. There is always one form
certificate on each side. A positive rank test may require different
polarities or several certificates on the same operand. The conclusion
is the certificate of the single-occurrence arithmetic constructor.
-/
namespace SIT.FragPositive.Binary
open FragNode Semantics Form FragBuss FragScan FragCheck
open Patterns (chain)
open NodeCert (cert cert_wf)
open FragName.Templates (arg arg_wf)
open FragTable (Model)
noncomputable section

structure Field where
  test : Test
  graph : Graph [0] (coded test)

structure Need where
  side : Bool
  field : Field

structure Transfer where
  tag : Words.Tok
  needs : List Need
  result : Field
  valid : ∀ (m : Model) (w : Bool → m.R.Word),
    (∀ j, Grammar.tallies.form m (w j)) →
    (∀ n ∈ needs, n.field.test m (w n.side)) →
    result.test m (m.R.word [tag] ⋄ w false ⋄ w true)

def Need.read (n : Need) : F := cert n.field.graph.body (hole n.side)

def Transfer.inputs (r : Transfer) : List F :=
  checked false :: checked true :: r.needs.map Need.read

def Transfer.goal (r : Transfer) : F :=
  cert r.result.graph.body (arg (raw r.tag))

theorem chain_wf {l : List F} {a : F} (hl : ∀ z ∈ l, z.WF) (ha : a.WF) :
    (chain l a).WF := by
  induction l with
  | nil => exact ha
  | cons x xs ih =>
    exact ⟨hl _ (List.mem_cons_self ..),ih (fun z hz => hl _ (List.mem_cons_of_mem _ hz))⟩

theorem chain_sem {D : Type} {M : Str D} {U : Bool → D → Prop} {σ : Val D}
    {l : List F} {a : F}
    (h : (∀ z ∈ l, Aux.sat M U σ z) → Aux.sat M U σ a) :
    Aux.sat M U σ (chain l a) := by
  induction l with
  | nil => exact h (by simp)
  | cons x xs ih =>
    intro hx
    apply ih
    intro g
    apply h
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hm
    · exact hx
    · exact g _ hm

def Produced (m : Model) (d : Words.Tok) (U : Bool → m.D → Prop) (x : m.D) :=
  ∃ a b : m.R.Word, (m.R.word [d] ⋄ a ⋄ b).code = x ∧ U false a.code ∧ U true b.code

theorem produced_at {D : Type} {R : Ops D} {i : Nat} (H : R.Models i) (hi : 1 ≤ i)
    (U : Bool → D → Prop) (σ : Val D) (d : Words.Tok) (j : Nat) :
    Aux.sat R.graphs U σ (arg (raw d) j) ↔ Produced (words H hi) d U (σ j) := by
  have v (τ : Val D) : Aux.sat R.graphs U τ (raw d) ↔ Produced (words H hi) d U (τ 0) :=
    sat_raw H hi U τ d
  unfold FragName.Templates.arg Logic.atVar
  split
  · next e => rw [e]; exact v σ
  · next e => simp [fol,Aux.sat,Str.atomic,Form.eq,e,v]

theorem extract {m : Model} {p : m.D → Prop} (h : State m Grammar.tallies.form p) :
    ∃ w : m.R.Word, p w.code ∧ Grammar.tallies.form m w ∧
      ∀ a : m.R.Word, p a.code → a = w := by
  obtain ⟨v,hv⟩ := h.1
  obtain ⟨w,e,hw⟩ := (h.2 v hv).1
  refine ⟨w,e.symm ▸ hv,hw,?_⟩
  intro a ha
  exact FragWord.Word.code_inj m.ind (((h.2 _ ha).2 _ hv).trans e.symm)

theorem Transfer.produces (r : Transfer) (m : Model) (U : Bool → m.D → Prop)
    (left : State m Grammar.tallies.form (U false))
    (right : State m Grammar.tallies.form (U true))
    (extra : ∀ n ∈ r.needs, State m n.field.test (U n.side)) :
    State m r.result.test (Produced m r.tag U) := by
  obtain ⟨a,ha,fa,ua⟩ := extract left
  obtain ⟨b,hb,fb,ub⟩ := extract right
  let w : Bool → m.R.Word := fun j => if j then b else a
  have arg (j) : U j (w j).code := by cases j <;> assumption
  have forms (j) : Grammar.tallies.form m (w j) := by cases j <;> assumption
  have goal := r.valid m w forms (by
    intro n hn
    obtain ⟨v,e,hv⟩ := ((extra n hn).2 _ (arg _)).1
    exact FragWord.Word.code_inj m.ind e ▸ hv)
  refine ⟨⟨_,a,b,rfl,ha,hb⟩,?_⟩
  rintro _ ⟨x,y,rfl,hx,hy⟩
  rw [ua _ hx,ub _ hy]
  refine ⟨⟨_,rfl,goal⟩,?_⟩
  rintro _ ⟨u,v,rfl,hu,hv⟩
  rw [ua _ hu,ub _ hv]

theorem Transfer.proof (r : Transfer) {i : Nat} (hi : 1 ≤ i) :
    FragCalc.Provable (T i).allowed (T i).axioms (chain r.inputs r.goal) := by
  have ch (j) : (checked j).WF := cert_wf isForm.wf (fun _ => trivial)
  have inputs (A : F) (h : A ∈ r.needs.map Need.read) : A.WF := by
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp h
    exact cert_wf n.field.graph.wf (fun _ => trivial)
  have target : r.goal.WF := cert_wf r.result.graph.wf (arg_wf (raw_wf _))
  refine complete_aux ⟨ch _,ch _,chain_wf inputs target⟩ ?_
  intro D R H U σ l u
  let m := words H hi
  apply chain_sem (l := r.needs.map Need.read)
  intro hs
  apply (sat_cert (m := m) U σ r.result.graph (A := arg (raw r.tag))
    (p := Produced m r.tag U) (fun τ j => produced_at H hi U τ _ j)).mpr
  have field (j : Bool) := sat_cert (m := m) U σ isForm
    (A := hole j) (p := U j) (fun _ _ => Iff.rfl)
  apply r.produces m U ((field false).mp l) ((field true).mp u)
  intro n hn
  exact (sat_cert (m := m) U σ n.field.graph
    (A := hole n.side) (p := U n.side) (fun _ _ => Iff.rfl)).mp
    (hs _ (List.mem_map.mpr ⟨n,hn,rfl⟩))

end
end SIT.FragPositive.Binary
