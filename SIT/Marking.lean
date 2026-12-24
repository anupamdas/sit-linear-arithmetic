import SIT.Checker

/-!
# Marking a fixed number of layers on every printed proof line

Mark the union of the top levels, with equality of literal formulas.
This overestimates the positions actually inspected by the axiom tests,
so it avoids a preliminary choice of justifications. The set of retained
words contains one extra level, enough to include every immediate child
of a marked formula. Traversals apply to finite formulas and proof lists.
-/

namespace SIT.Marking
open Form Replay

def children : Fm → List Fm
  | .atom _ => []
  | .hole i _ => nomatch i
  | .imp a b | .iff a b => [a,b]
  | .neg a | .all _ a | .bd _ _ a => [a]

variable {a c : Fm} {p b : List Fm} {d : Nat}

theorem shorter (h : c ∈ children a) : c.len < a.len := by
  cases a with
  | hole i => cases i
  | atom => simp [children] at h
  | imp | iff =>
    simp [children] at h
    rcases h with rfl|rfl <;> simp only [len] <;> omega
  | neg | all | bd =>
    simp only [children, List.mem_singleton] at h
    subst c
    simp only [len]
    omega

/-- Every binary node pays for both children's separators from its own
separator and its constructor token. Unary nodes only need one separator. -/
theorem children_cost (a : Fm) : cost weight (children a) ≤ weight a := by
  cases a with
  | hole i => cases i
  | _ => simp only [children, cost, weight, len] <;> omega

theorem forest_cost (p : List Fm) : cost weight (p.flatMap children) ≤ cost weight p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons a p ih =>
    rw [List.flatMap_cons, cost_append]
    exact Nat.add_le_add (children_cost a) ih

/-- Includes the roots, so level 0 is never empty on a nonempty proof. -/
def marks : Nat → List Fm → List Fm
  | 0, p => p
  | d+1, p => p ++ (marks d p).flatMap children

theorem root (d : Nat) (h : a ∈ p) : a ∈ marks d p := by
  cases d with
  | zero => exact h
  | succ d => exact List.mem_append_left _ h

theorem next (h : a ∈ marks d p) (hc : c ∈ children a) :
    c ∈ marks (d+1) p :=
  List.mem_append_right p (List.mem_flatMap.mpr ⟨a,h,hc⟩)

theorem marks_step (h : a ∈ marks d p) : a ∈ marks (d+1) p := by
  induction d generalizing a with
  | zero => exact root 1 h
  | succ d ih =>
    rcases List.mem_append.mp h with h|h
    · exact root _ h
    · obtain ⟨x,hx,ha⟩ := List.mem_flatMap.mp h
      exact next (ih hx) ha

theorem marks_mono {k : Nat} (h : a ∈ marks d p) (hle : d ≤ k) : a ∈ marks k p := by
  induction hle with
  | refl => exact h
  | step _ ih => exact marks_step ih

theorem marks_budget (d : Nat) (p : List Fm) :
    cost weight (marks d p) ≤ (d+1) * cost weight p := by
  induction d with
  | zero => simp [marks]
  | succ d ih =>
    rw [marks, cost_append, Nat.succ_mul, Nat.add_comm (cost weight p)]
    exact Nat.add_le_add_right (Nat.le_trans (forest_cost _) ih) _

private def unique : List Fm → List Fm
  | [] => []
  | x :: xs => if x ∈ xs then unique xs else x :: unique xs

private theorem mem_unique : a ∈ unique p ↔ a ∈ p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [unique]
    split
    · next h =>
      rw [ih,List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => e.symm ▸ h) id⟩
    · simp only [List.mem_cons, ih]

private theorem distinct_unique (p : List Fm) : (unique p).Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [unique]
    split
    · exact ih
    · next h => exact List.nodup_cons.mpr ⟨fun hx => h (mem_unique.mp hx),ih⟩

private theorem cost_unique (p : List Fm) : cost weight (unique p) ≤ cost weight p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [unique]
    split
    · exact Nat.le_trans ih (Nat.le_add_left _ _)
    · exact Nat.add_le_add_left ih _

def retained (d : Nat) (p : List Fm) : List Fm := unique (marks (d+1) p)

theorem retained_iff : a ∈ retained d p ↔ a ∈ marks (d+1) p := mem_unique

theorem keep (h : a ∈ marks d p) : a ∈ retained d p := retained_iff.mpr (marks_step h)

theorem child (h : a ∈ marks d p) (hc : c ∈ children a) : c ∈ retained d p :=
  retained_iff.mpr (next h hc)

theorem distinct (d : Nat) (p : List Fm) : (retained d p).Nodup := distinct_unique _

/-- No duplication charge for a propagated mark. This is a bound on
the sum of the full sizes, with one separator per distinct word. -/
theorem budget (d : Nat) (p : List Fm) :
    cost weight (retained d p) ≤ (d+2) * cost weight p :=
  Nat.le_trans (cost_unique _) (marks_budget (d+1) p)

def height {P : Type} : Form P → Nat
  | .atom _ | .hole .. => 0
  | .imp a b | .iff a b => max (height a) (height b) + 1
  | .neg a | .all _ a | .bd _ _ a => height a + 1

def depth (b : List Fm) (a : Fm) := 8 + height a + (b.map height).sum

def fallback : Fm := Form.eq 0 0

def prune (m : List Fm) : Fm → Fm
  | .atom x => if atom x ∈ m then atom x else fallback
  | .hole i _ => nomatch i
  | .imp a b => if imp a b ∈ m then imp (prune m a) (prune m b) else fallback
  | .iff a b => if iff a b ∈ m then iff (prune m a) (prune m b) else fallback
  | .neg a => if neg a ∈ m then neg (prune m a) else fallback
  | .all x a => if all x a ∈ m then all x (prune m a) else fallback
  | .bd x y a => if bd x y a ∈ m then bd x y (prune m a) else fallback

theorem prune_unmarked {m : List Fm} (h : a ∉ m) : prune m a = fallback := by
  cases a with
  | hole i => cases i
  | _ => rw [prune, if_neg h]

private theorem atom_min (c : Atom) : 2 ≤ c.len := by
  cases c <;> simp [Atom.len,Atom.vars,varLen] <;> omega

theorem len_min (a : Fm) : 2 ≤ a.len := by
  induction a with
  | hole i => cases i
  | atom c => exact atom_min c
  | _ => simp only [len]; omega

theorem prune_len (m : List Fm) (a : Fm) : (prune m a).len ≤ 2 * a.len := by
  have hf : ∀ a : Fm, fallback.len ≤ 2 * a.len := by
    intro x
    have hs : fallback.len = 3 := rfl
    have := len_min x
    omega
  induction a with
  | hole i => cases i
  | _ => rw [prune]; split
         · simp only [len]; omega
         · exact hf _

theorem prune_bounded (m : List Fm) (h : a.bounded = true) : (prune m a).bounded = true := by
  induction a with
  | hole i => cases i
  | atom => rw [prune]; split <;> rfl
  | all => contradiction
  | imp a b ia ib | iff a b ia ib =>
    have ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    rw [prune]; split
    · exact Bool.and_eq_true_iff.mpr ⟨ia ha,ib hb⟩
    · rfl
  | neg a ih =>
    rw [prune]; split
    · exact ih h
    · rfl
  | bd x y a ih =>
    have ⟨hne,ha⟩ := Bool.and_eq_true_iff.mp h
    rw [prune]; split
    · exact Bool.and_eq_true_iff.mpr ⟨hne,ih ha⟩
    · rfl

theorem prune_absent (m : List Fm) {i : Nat} (hi : i ≠ 0) (h : i ∉ a.vars) :
    i ∉ (prune m a).vars := by
  have hf : i ∉ fallback.vars := by simp [fallback, Form.eq, vars, Atom.vars, hi]
  induction a with
  | hole i => cases i
  | atom => rw [prune]; split <;> assumption
  | imp a b ia ib | iff a b ia ib =>
    simp [vars] at h
    rw [prune]; split
    · simp [vars,ia h.1,ib h.2]
    · exact hf
  | neg a ih =>
    rw [prune]; split
    · exact ih h
    · exact hf
  | all x a ih =>
    simp [vars] at h
    rw [prune]; split
    · simp [vars,h.1,ih h.2]
    · exact hf
  | bd x y a ih =>
    simp [vars] at h
    rw [prune]; split
    · simp [vars,h.1,h.2.1,ih h.2.2]
    · exact hf

/-- The same literal hole, even at different depths, is always replaced
by the same pruned formula. The proof uses only the explicit pattern. -/
theorem prune_pattern {P : Type} (t : Form P) (f : P → Nat → Fm)
    {k : Nat} (h : t.subst f ∈ marks k p) (ht : k + height t ≤ d) :
    prune (marks d p) (t.subst f) = t.subst (fun i x => prune (marks d p) (f i x)) := by
  induction t generalizing k with
  | atom =>
    exact (if_pos (marks_mono h (by omega)) :
      (if _ ∈ marks d p then _ else fallback) = _)
  | hole => rfl
  | neg a ih | all _ a ih | bd _ _ a ih =>
    have h' := next h (c := a.subst f) (by simp [subst,children])
    simp only [height] at ht
    simp only [subst] at h ⊢
    rw [prune, if_pos (marks_mono h (by omega)), ih h' (by omega)]
  | imp a b ia ib | iff a b ia ib =>
    have ha := next h (c := a.subst f) (by simp [subst,children])
    have hb := next h (c := b.subst f) (by simp [subst,children])
    simp only [height] at ht
    simp only [subst] at h ⊢
    rw [prune, if_pos (marks_mono h (by omega)), ia ha (by omega), ib hb (by omega)]

theorem prune_fixed (h : a ∈ p) (ht : height a ≤ d) : prune (marks d p) a = a := by
  have e : ∀ f : Empty → Nat → Fm, a.subst f = a := by
    intro f
    clear h ht
    induction a with
    | hole i => cases i
    | _ => simp_all [subst]
  have h' := prune_pattern a (fun i _ => nomatch i) (root 0 (by rw [e]; exact h))
    (d := d) (by omega)
  rwa [e,e] at h'

theorem prune_final {b : List Fm} (p : List Fm) (a : Fm) :
    prune (marks (depth b a) (p ++ [a])) a = a :=
  prune_fixed (by simp) (by unfold depth; omega)

end SIT.Marking
