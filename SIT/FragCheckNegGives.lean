import SIT.FragCheckBinaryGives
import SIT.FragCheckNegPrint

/-! # Negation requests on the actual table and proof streams -/
namespace SIT.FragPositive.Negation
open FragNode FragNode.Pass FragBuss FragScan FragMatrixScan FragCheck Words FragLengthGraph
open FragNode.Names (hp bundle grammar)
open FragModal.Replay (Available)
open FragScan.Grammar (tallies)
open FragTable (Model)
open FragCalc.Stable (Rate)
open Binary (line_change stored_cost sign_request)
noncomputable section

variable {i : Nat} {D : Type} {R : Ops D} {H : R.Models i} {hi : 1 ≤ i}
variable {q b p t x y : H.ring.Word} {W : List Nat} {E k : Nat} {n : D}
local notation "μ" => words H hi

structure Ready {m : Model} (i : Nat) (q w : m.R.Word) (z : Request) (r : Transfer) : Prop where
  mem : r ∈ rules lengthF i
  body : r.result.graph.body = test i z
  facts : ∀ n ∈ r.needs, m.stream.member q (line (m := m.h.toGraphModel)
    (positive (Nat.le_refl 1)) n.graph.body w)

theorem ready {m : Model} {a w q : m.R.Word} (hf : tallies.form m a)
    (f : items i q a w (requests i)) (z : Request) (hz : z ∈ requests i)
    (h : needed i (m.R.word [.neg] ⋄ a) z) :
    ∃ r, Ready i q w z r := by
  cases z with
  | form => exact ⟨form,by simp [rules],rfl,by simp [form]⟩
  | well =>
    refine ⟨well,by simp [rules],rfl,?_⟩
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact f .well (by simp [requests]) ((WellBounds.tag (by decide : Tok.neg ≠ .bd)).mp h)
  | absent =>
    refine ⟨absent,by simp [rules],rfl,?_⟩
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact f .absent (by simp [requests]) (hf.scan.neg.absent_iff.mp h)
  | sign k b =>
    refine ⟨rank lengthF k b,List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le (sign_request.mp hz)),
        by cases b <;> simp⟩),rfl,?_⟩
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact f (.sign k (!b)) (sign_request.mpr (sign_request.mp hz))
      ((Guarded.neg (tallies.form_neg hf) hf lengthF k b).mp h)
  | matrix =>
    refine ⟨matrix lengthF i,by simp [rules],rfl,?_⟩
    intro r hr
    simp only [matrix,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact f .well (by simp [requests]) ((WellBounds.tag (by decide : Tok.neg ≠ .bd)).mp h.2.1)
    · exact f .absent (by simp [requests]) (hf.scan.neg.absent_iff.mp h.2.2.1)
    · exact f (.sign i false) (sign_request.mpr (Nat.le_refl _))
        ((Guarded.neg (tallies.form_neg hf) hf lengthF i true).mp h.2.2.2)

def RateFor (hi : 1 ≤ i) (W : List Nat) (E : Nat) :=
  ∀ r ∈ rules lengthF i, Rate (hp hi) (Pass.cost W) 0 E (r.assumptions W) (r.output W)

theorem budget (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∃ E, RateFor hi W E := by
  obtain ⟨xs,h⟩ := common_rate hi (hp hi) (rules lengthF i)
  exact ⟨xs,fun W hw cov => h W hw cov (Pass.cost W) 0⟩

theorem produce (rate : RateFor hi W E)
    (ht : (μ).stream.checked (row W k (μ) n p) t)
    (inv : invariant i (m := μ) t q)
    (node : (layout W).node (Names.graph W (μ)) t ((μ).R.word [.neg] ⋄ x) b)
    (z : Request) (hz : z ∈ requests i)
    (need : needed (m := μ) i ((μ).R.word [.neg] ⋄ x) z) :
    Gives (m := μ) i E q ((μ).R.word [.neg] ⋄ x) b z := by
  obtain ⟨w,hx,rfl⟩ := Layout.node_unary node (j := true) rfl
  obtain ⟨hf,hw⟩ := Layout.input_form hx
  have f : items (m := μ) i q x w (requests i) := by
    obtain ⟨v,h⟩ := hw
    exact inv.2 v _ _ h
  obtain ⟨r,hr⟩ := ready hf f z hz need
  let A := (μ).R.word [.neg] ⋄ x
  have cost := stored_cost (H := H) (hi := hi) (a := A) ht hw (FragWord.Word.right_le_cat_scale (μ).ind.laws _ _)
  have g := GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi)
  have hq := inv.1
  unfold good labels at hq
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi)] at hq
  unfold Gives labels cert
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi),line_change H hi,
    ← hr.body]
  refine r.emit (m := bundle H hi) (hp := hp hi) (rate r hr.mem) g (q := q) (a := A) hq
    (Wrapped.printed (H := H) (hi := hi) (stored_wrap ht hw)) cost ?_ ?_
  · have l := f .form (by simp [requests]) trivial
    unfold cert test at l
    rw [line_change H hi] at l
    exact Available.earlier l _ _
  · intro j hj
    have l := hr.facts j hj
    rw [line_change H hi] at l
    exact Available.earlier l _ _

end
end SIT.FragPositive.Negation
