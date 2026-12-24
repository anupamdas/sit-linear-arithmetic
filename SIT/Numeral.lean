import SIT.Arithmetic
import SIT.Internal

/-!
# Relational numerals

The core numeral has only variable 0 free.  To take a successor we use
the given successor graph on 0 and 1, then pass the result back to 0
by equality.  The same equality device passes a numeral to an arbitrary
variable.  The existence proofs use only the Hilbert rules.  The separate
semantic proofs identify the values in the standard model.
-/

namespace SIT.Numeral

open Arithmetic Internal Form

def core : Nat → Fm
  | 0 => atom (.zero 0)
  | n + 1 => ex 1 (conj (ex 0 (conj (core n) (atom (.succ 0 1)))) (Form.eq 0 1))

def num (x n : Nat) : Fm :=
  if x = 0 then core n else ex 0 (conj (core n) (Form.eq 0 x))

theorem core_wf (n : Nat) : (core n).WF := by
  induction n with
  | zero => trivial
  | succ n ih => simp [core, ex, conj, Form.eq, WF, ih]

theorem core_fresh {y : Nat} (n : Nat) (h : y ≠ 0) : (core n).Fresh y := by
  cases n with
  | zero => simp [core, Fresh, Atom.vars, h]
  | succ n =>
    by_cases he : y = 1
    · simp [core, ex, Fresh, he]
    · simp [core, ex, conj, Form.eq, Fresh, Atom.vars, h, he, core_fresh n h]
termination_by n

theorem wf (x n : Nat) : (num x n).WF := by
  simp [num, ex, conj, Form.eq, WF, core_wf]
  split <;> simp [WF, core_wf]

theorem fresh {x y : Nat} (n : Nat) (h : y ≠ x) : (num x n).Fresh y := by
  unfold num
  split
  · next he => exact core_fresh n (he ▸ h)
  · by_cases hz : y = 0
    · simp [ex, Fresh, hz]
    · simp [ex, conj, Form.eq, Fresh, Atom.vars, h, hz, core_fresh n hz]

/-! ## Object-theory proofs -/

private theorem strip (ws : List Nat) {a : Fm}
    (h : Provable base (ws.foldr Form.all a)) : Provable base a := by
  induction ws with
  | nil => exact h
  | cons x xs ih => exact ih ((Provable.ax (.t x (xs.foldr Form.all a))).mp h)

theorem from_base {a : Fm} (ha : close a ∈ base) : Provable base a := by
  apply strip (List.range 7)
  change Provable base (close a)
  simpa only [embed_empty] using (Provable.ax (P := Empty) (.basic _ ha))

theorem zero_exists : Provable base (ex 0 (atom (.zero 0)) : Fm) :=
  from_base (by decide)

theorem succ_exists : Provable base (ex 1 (atom (.succ 0 1)) : Fm) :=
  from_base (by decide)

/-- Given a witness for A and an available existential for B, bind the
old variable inside and the new variable outside. Only A has a freshness
requirement, as B can depend on the old variable. -/
theorem transfer {x y : Nat} {A B : Fm}
    (aw : A.WF) (bw : B.WF) (af : A.Fresh y)
    (ha : Provable base (ex x A)) (hb : Provable base (ex y B)) :
    Provable base (ex y (ex x (conj A B))) := by
  let C := ex y (ex x (conj A B))
  let d := HProp.hilbertModal base Empty
  have cw : C.WF := by simp [C, ex, conj, WF, aw, bw]
  have cx : C.Fresh x := by simp [C, ex, Fresh]
  have cy : C.Fresh y := by simp [C, ex, Fresh]
  have introC : Provable base (imp (conj A B) C) :=
    d.chain (into_ex _ x) (into_ex _ y)
  have step : Provable base (imp B (imp A C)) :=
    d.swap (d.chain (pair A B) (d.post introC B))
  have vac : Provable base (imp (imp A C) (all y (imp A C))) :=
    d.vac_imp (Provable.vac_of_fresh aw af) (Provable.vac_of_fresh cw cy)
  have ac := (eliminate step vac).mp hb
  exact (eliminate ac (Provable.vac_of_fresh cw cx)).mp ha

theorem core_total (n : Nat) : Provable base (ex 0 (core n)) := by
  induction n with
  | zero => exact zero_exists
  | succ n ih =>
    have nextval := transfer (core_wf n) (by trivial) (core_fresh n (by decide : 1 ≠ 0))
      ih succ_exists
    have eqval : Provable base (ex 0 (Form.eq 0 1) : Fm) :=
      .ax (.den 0 1 (by decide))
    exact transfer (by simp [ex, conj, WF, core_wf]) (by trivial)
      (by simp [ex, Fresh]) nextval eqval

theorem total (x n : Nat) : Provable base (ex x (num x n)) := by
  by_cases hz : x = 0
  · subst x; simpa [num] using core_total n
  · rw [num, if_neg hz]
    let d := HProp.hilbert base Empty
    have hd : Provable base (ex x (Form.eq x 0) : Fm) := .ax (.den x 0 hz)
    have he : Provable base (ex x (Form.eq 0 x) : Fm) := by
      have hs : Provable base (imp (Form.eq x 0) (ex x (Form.eq 0 x)) : Fm) :=
        d.chain (.ax (.eqSymm x 0)) (into_ex _ x)
      exact (eliminate hs (Provable.vac_of_fresh
        (by simp [ex, Form.eq, WF]) (by simp [ex, Fresh]))).mp hd
    exact transfer (core_wf n) (by trivial) (core_fresh n hz) (core_total n) he

/-! ## Standard interpretation -/

theorem core_sat (σ : Val) (n : Nat) : sat σ (core n) ↔ σ 0 = n := by
  induction n generalizing σ with
  | zero => rfl
  | succ n ih =>
    simp [core, sat_ex, sat_conj, ih, Form.eq, sat, atomSat, Arithmetic.set]

theorem sat_iff (σ : Val) (x n : Nat) : sat σ (num x n) ↔ σ x = n := by
  by_cases hz : x = 0
  · subst x; simpa [num] using core_sat σ n
  · simp [num, hz, sat_ex, sat_conj, core_sat, Form.eq, sat, atomSat, Arithmetic.set, eq_comm]

theorem core_len (n : Nat) : (core n).len = 23 * n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [core, ex, conj, Form.eq, len, Atom.len, Atom.vars, varLen, ih]
    omega

theorem num_len (x n : Nat) :
    (num x n).len = if x = 0 then 23 * n + 2 else 23 * n + x + 12 := by
  unfold num
  split <;> simp [ex, conj, Form.eq, len, Atom.len, Atom.vars, varLen, core_len] <;> omega

theorem num_len_le (x n : Nat) : (num x n).len ≤ 23 * n + x + 12 := by
  rw [num_len]
  split <;> omega

end SIT.Numeral
