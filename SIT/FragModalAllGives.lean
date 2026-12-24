import SIT.FragModalAllEmit
import SIT.FragModalAllBudget
import SIT.FragNodeItems

/-! # The ordinary universal clauses on actual stored entries -/
namespace SIT.FragPositive.Quantifier
open FragNode FragNode.Pass FragNode.Names FragScan FragMatrixScan FragBuss
open FragScan.Grammar (tallies)
open FragModal.Replay (Available)
noncomputable section
variable {i k E : Nat} {D : Type} {R : Ops D} {H : R.Models i} {hi : 1 ≤ i}
    {W : List Nat} {n : D} {p t q x y b : H.ring.Word}
local notation "μ" => words H hi
local notation "M" => bundle H hi

theorem component (k : Mode) (hx : x.isName) (hf : tallies.form (μ) y)
    (need : needed (m := μ) i ((μ).R.word [.all] ⋄ x ⋄ y) (request k)) :
    needed (m := μ) i y (request k) ∧ (k = .absent → x ≠ (μ).R.word (Words.varWord 1)) := by
  cases k with
  | form => exact ⟨trivial,by simp⟩
  | well =>
    have h : WellBounds ((μ).R.word [.all] ⋄ x ⋄ y) := need
    exact ⟨h.right.right,by simp⟩
  | absent =>
    have h := (Laws.all hx hf.scan).absent_iff.mp need
    exact ⟨h.2,fun _ => h.1⟩

theorem simple (rate : RateFor hi W E)
    (ht : (μ).stream.checked (row W k (μ) n p) t)
    (inv : invariant i (m := μ) t q)
    (hx : x.isName) (hf : tallies.form (μ) y)
    (node : (layout W).node (Names.graph W (μ)) t ((μ).R.word [.all] ⋄ x ⋄ y) b)
    (r : Mode) (need : needed (m := μ) i ((μ).R.word [.all] ⋄ x ⋄ y) (request r)) :
    Gives (m := μ) i E q ((μ).R.word [.all] ⋄ x ⋄ y) b (request r) := by
  obtain ⟨C,J,names,tests,rates⟩ := rate
  obtain ⟨u,v,hu,hv,rfl⟩ := Layout.node_binary (j := false) (l := true)
    (fun h => (Names.graph_out h).1) node rfl hx
  have hu' : Names.graph W (μ) x u := hu
  have l := (Layout.input_form hv).2
  have pr := (stored_wrap (W := W) (k := k) ht l).printed (H := H) (hi := hi)
  obtain ⟨w,hr,ew⟩ := Names.unwrapped (H := H) (hi := hi) hu'
  have pu : Binary.Printed (hp hi) (grammar H hi) W u := ew.symm ▸
    Binary.printed_wrap (m := M) (hp hi) W (FragName.Templates.Describes.out hr).2.1
  obtain ⟨z,hz⟩ := FragName.Templates.flag_exists (m := M) x
  have g := FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi)
  let A := (μ).R.word [.all] ⋄ x ⋄ y
  let K := Pass.cost W + Names.cost W
  have lx : R.le x.scale (FragModal.Replay.weight (M) A) :=
    H.ring.trans ((Inside.left (m := μ) x y).trans (Inside.right ((μ).R.word [.all]) _)).le
      (FragWord.Word.left_le_cat_scale (μ).ind A (μ).stream.sep)
  have ly : R.le y.scale (FragModal.Replay.weight (M) A) :=
    H.ring.trans ((Inside.right (m := μ) x y).trans (Inside.right ((μ).R.word [.all]) _)).le
      (FragWord.Word.left_le_cat_scale (μ).ind A (μ).stream.sep)
  have su : R.le u.scale (FragModal.power H.ring (FragModal.Replay.weight (M) A) (K+1)) :=
    H.ring.trans (Names.graph_out hu').2.2.2 (H.ring.trans
      (FragModal.Replay.power_le_power (m := M) x (by unfold K; omega))
      (FragModal.power_mono (R := H.ring) lx _))
  have sv : R.le v.scale (FragModal.power H.ring (FragModal.Replay.weight (M) A) (K+1)) :=
    H.ring.trans (stored_bound (W := W) (d := k) ht l) (H.ring.trans
      (FragModal.Replay.power_le_power (m := M) y (by unfold K; omega))
      (FragModal.power_mono (R := H.ring) ly _))
  have hq := inv.1
  unfold good labels at hq
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi)] at hq
  have he : test i (request r) = (field r).graph.body := by cases r <;> rfl
  unfold Gives labels
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi),
    Binary.cert_transfer H hi,he]
  refine emit (m := M) (q := q) (a := A) (rates r z) g hq pu pr su sv
    (graph_available names hu' hz lx (Nat.le_add_right _ _)) ?_ ?_ ?_
  · obtain ⟨s,hs⟩ := l
    have h := inv.2 s _ _ hs .form (by simp [requests]) trivial
    rw [Binary.cert_transfer H hi] at h
    exact Available.earlier h _ _
  · obtain ⟨s,hs⟩ := l
    have h := inv.2 s _ _ hs (request r) (by cases r <;> simp [request,requests])
      (component (H := H) (hi := hi) r hx hf need).1
    rw [Binary.cert_transfer H hi,he] at h
    exact Available.earlier h _ _
  · intro e
    have h := (graph_test tests hu').2 ((component (H := H) (hi := hi) r hx hf need).2 e)
    exact h.available lx (Nat.le_add_left _ _)

theorem produce (rate : RateFor hi W E)
    (ht : (μ).stream.checked (row W k (μ) n p) t)
    (inv : invariant i (m := μ) t q)
    (hx : x.isName) (hf : tallies.form (μ) y)
    (node : (layout W).node (Names.graph W (μ)) t ((μ).R.word [.all] ⋄ x ⋄ y) b)
    (z : Request) (basic : z = .form ∨ z = .well ∨ z = .absent)
    (need : needed (m := μ) i ((μ).R.word [.all] ⋄ x ⋄ y) z) :
    Gives (m := μ) i E q ((μ).R.word [.all] ⋄ x ⋄ y) b z := by
  rcases basic with rfl|rfl|rfl
  · exact simple rate ht inv hx hf node .form need
  · exact simple rate ht inv hx hf node .well need
  · exact simple rate ht inv hx hf node .absent need

end
end SIT.FragPositive.Quantifier
