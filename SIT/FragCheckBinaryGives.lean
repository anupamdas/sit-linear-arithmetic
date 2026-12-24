import SIT.FragCheckBinaryItems

/-! # Actual binary certificate steps for the guarded table pass -/
namespace SIT.FragPositive.Binary
open FragNode FragNode.Pass FragBuss FragScan FragMatrixScan FragCheck Words FragLengthGraph
open FragNode.Names (hp bundle grammar)
open FragModal.Replay (Available)
open FragScan.Grammar (tallies)
open FragTable (Model)
open FragCalc.Stable (Rate)
noncomputable section

variable {i : Nat} {D : Type} {R : Ops D} {H : R.Models i} {hi : 1 ≤ i}
variable {q b p t x y : H.ring.Word} {W : List Nat} {E k : Nat} {n : D}
local notation "μ" => words H hi

theorem line_change (H : R.Models i) (hi : 1 ≤ i) (F : Fm) (x : H.ring.Word) :
    line (m := (μ).h.toGraphModel) (positive (Nat.le_refl 1)) F x =
    line (m := bundle H hi) (hp hi) F x := by
  simp only [line,NodeCert.leaf,NodeCert.cert,Form.conj,Form.ex,Logic.atVar,fol,
    FragModal.Model.print,FragModal.Model.print_embed,if_true,if_neg (by decide : 2 ≠ 0)]
  rfl

theorem stored_cost {a : H.ring.Word}
    (ht : (μ).stream.checked (row W k (μ) n p) t)
    (hx : (μ).stream.lookup t x y) (le : R.le x.scale a.scale) :
    R.le y.scale (FragModal.power H.ring (FragModal.Replay.weight (bundle H hi) a)
      (Pass.cost W + 1)) := by
  have u := H.ring.trans le (FragWord.Word.left_le_cat_scale (μ).ind.laws a (μ).stream.sep)
  exact H.ring.trans (stored_bound ht hx) (H.ring.trans (FragTable.power_mono (m := μ) u _)
    (FragModal.Replay.power_le_power (m := bundle H hi) ((μ).stream.cat a (μ).stream.sep)
      (Nat.le_succ _)))

def RateFor (hi : 1 ≤ i) (W : List Nat) (E : Nat) :=
  ∀ r ∈ rules lengthF i, Rate (hp hi) (Pass.cost W) 0 E (r.assumptions W) (r.output W)

theorem step (rate : RateFor hi W E)
    (ht : (μ).stream.checked (row W k (μ) n p) t)
    (inv : invariant i (m := μ) t q)
    {d : Tok} {a w : Bool → H.ring.Word}
    (lookup : ∀ j, (μ).stream.lookup t (a j) (w j))
    {z : Request} {r : Transfer} (ready : Ready (m := μ) i q w d z r) :
    Gives (m := μ) i E q ((μ).R.word [d] ⋄ a false ⋄ a true)
      (combine (m := bundle H hi) (hp hi) W d (w false) (w true)) z := by
  let A := (μ).R.word [d] ⋄ a false ⋄ a true
  have cost (j) : R.le (w j).scale
      (FragModal.power H.ring (FragModal.Replay.weight (bundle H hi) A) (Pass.cost W + 1)) := by
    apply stored_cost ht (lookup j)
    refine H.ring.trans ?_ (FragWord.Word.right_le_cat_scale (μ).ind.laws _ _)
    cases j
    · exact FragWord.Word.left_le_cat_scale (μ).ind.laws _ _
    · exact FragWord.Word.right_le_cat_scale (μ).ind.laws _ _
  have g := GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi)
  have hq := inv.1
  unfold good labels at hq
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi)] at hq
  unfold Gives labels cert
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi),line_change H hi,
    ← ready.tag,← ready.body]
  have u := r.emit (m := bundle H hi) (hp := hp hi) (rate r ready.mem) (slots_two ready.mem) g (q := q) (a := A) hq w
    (fun j => Wrapped.printed (stored_wrap ht (lookup j))) cost
  rw [ready.tag] at u
  rw [ready.tag]
  apply u
  · intro j
    obtain ⟨v,hv⟩ := lookup j
    have l := inv.2 v _ _ hv .form (by simp [requests]) trivial
    unfold cert test at l
    rw [line_change H hi] at l
    exact Available.earlier l _ _
  · intro j hj
    have l := ready.facts j hj
    rw [line_change H hi] at l
    exact Available.earlier l _ _

theorem produce (rate : RateFor hi W E)
    (ht : (μ).stream.checked (row W k (μ) n p) t)
    (inv : invariant i (m := μ) t q)
    {d : Tok} (hd : d = .imp ∨ d = .iff)
    (hf : tallies.form (μ) x)
    (node : (layout W).node (Names.graph W (μ)) t ((μ).R.word [d] ⋄ x ⋄ y) b)
    (z : Request) (hz : z ∈ requests i)
    (need : needed (m := μ) i ((μ).R.word [d] ⋄ x ⋄ y) z) :
    Gives (m := μ) i E q ((μ).R.word [d] ⋄ x ⋄ y) b z := by
  have slots : Grammar.slots d = [true,true] := by rcases hd with rfl|rfl <;> rfl
  obtain ⟨u,v,hu,hv,rfl⟩ := Layout.node_binary (fun h => (Names.graph_out h).1) node slots hf
  let a : Bool → H.ring.Word := fun j => if j then y else x
  let w : Bool → H.ring.Word := fun j => if j then v else u
  have parts (j : Bool) : tallies.form (μ) (a j) ∧ (μ).stream.lookup t (a j) (w j) := by
    cases j
    · exact Layout.input_form hu
    · exact Layout.input_form hv
  have f (j) : items (m := μ) i q (a j) (w j) (requests i) := by
    obtain ⟨r,h⟩ := (parts j).2
    exact inv.2 r _ _ h
  have ready : ∃ r, Ready (m := μ) i q w d z r := by
    rcases hd with rfl|rfl
    · exact ready_imp (fun j => (parts j).1) f z hz need
    · exact ready_iff (fun j => (parts j).1) f z hz need
  obtain ⟨r,h⟩ := ready
  exact step rate ht inv (a := a) (fun j => (parts j).2) h

theorem budget (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∃ E, RateFor hi W E := by
  obtain ⟨xs,h⟩ := binary_library hi (hp hi) lengthF i
  exact ⟨xs,fun W hw cov => h W hw cov (Pass.cost W) 0⟩
end
end SIT.FragPositive.Binary
