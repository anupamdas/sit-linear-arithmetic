import SIT.Internal
import SIT.AuxCode

namespace SIT.Aux
variable {P : Type}
open Form

structure World (P : Type) (b : List Fm) where
  holds : Form P → Prop
  thm : ∀ {a : Form P}, Provable b a → holds a
  imp : ∀ a c : Form P, holds (a.imp c) ↔ (holds a → holds c)
  neg : ∀ a : Form P, holds a.neg ↔ ¬ holds a

variable {b : List Fm} {a c : Form P} {x y : Nat}

def Rel (x : Nat) (w u : World P b) : Prop :=
  ∀ a, w.holds (Form.all x a) → u.holds a

def Rich (w : World P b) : Prop :=
  ∀ (x : Nat) (a : Form P), a.WF → w.holds (ex x a) → ∀ l : List Nat,
    ∃ y, y ∉ l ∧ w.holds (ex x (conj (Form.eq x y) a))

namespace World
variable (w : World P b)

theorem mp (h : w.holds (a.imp c)) (ha : w.holds a) : w.holds c :=
  (w.imp _ _).mp h ha

theorem ax {a : Form P} (ha : Ax b P a) : w.holds a := w.thm (.ax ha)

theorem iff_iff (a c : Form P) : w.holds (a.iff c) ↔ (w.holds a ↔ w.holds c) := by
  constructor
  · intro h
    exact ⟨(w.imp _ _).mp (w.mp (w.ax (.iL _ _)) h),
      (w.imp _ _).mp (w.mp (w.ax (.iR _ _)) h)⟩
  · intro h
    exact w.mp (w.mp (w.ax (.iI _ _)) ((w.imp _ _).mpr h.mp)) ((w.imp _ _).mpr h.mpr)

theorem conj_iff (a c : Form P) : w.holds (conj a c) ↔ (w.holds a ∧ w.holds c) := by
  classical
  simp [conj, w.neg, w.imp]

end World
end SIT.Aux
