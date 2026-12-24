import SIT.Internal
import SIT.Words

namespace SIT.Canon
open Form

structure World (b : List Fm) where
  holds : Fm → Prop
  thm : ∀ {a : Fm}, Provable b a → holds a
  imp : ∀ a c : Fm, holds (a.imp c) ↔ (holds a → holds c)
  neg : ∀ a : Fm, holds a.neg ↔ ¬ holds a

variable {b : List Fm} {a c : Fm} {x y : Nat}

def Rel (x : Nat) (w u : World b) : Prop :=
  ∀ a, w.holds (Form.all x a) → u.holds a

def Rich (w : World b) : Prop :=
  ∀ (x : Nat) (a : Fm), a.WF → w.holds (ex x a) → ∀ l : List Nat,
    ∃ y, y ∉ l ∧ w.holds (ex x (conj (Form.eq x y) a))

namespace World
variable (w : World b)

theorem mp (h : w.holds (a.imp c)) (ha : w.holds a) : w.holds c :=
  (w.imp _ _).mp h ha

theorem ax {a : Fm} (ha : Ax b Empty a) : w.holds a := w.thm (.ax ha)

theorem iff_iff (a c : Fm) : w.holds (a.iff c) ↔ (w.holds a ↔ w.holds c) := by
  constructor
  · intro h
    exact ⟨(w.imp _ _).mp (w.mp (w.ax (.iL _ _)) h),
      (w.imp _ _).mp (w.mp (w.ax (.iR _ _)) h)⟩
  · intro h
    exact w.mp (w.mp (w.ax (.iI _ _)) ((w.imp _ _).mpr h.mp)) ((w.imp _ _).mpr h.mpr)

theorem conj_iff (a c : Fm) : w.holds (conj a c) ↔ (w.holds a ∧ w.holds c) := by
  classical
  simp [conj, w.neg, w.imp]

end World
end SIT.Canon
