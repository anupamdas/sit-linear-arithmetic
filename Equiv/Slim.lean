import Equiv.Bands
/-! Restrict Rank.Face.domain to finite bands. -/

namespace Rank.Face
open SIT SIT.FragBuss SIT.Sharp Blocks SIT.Presentation.Bands
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {R : Ops D} (V : Face A R) (G : Grid A) {x y j u m : D}

abbrev few (x : D) := Holds G (V.val x)

variable {G V}

theorem few.length (h : V.few G x) : V.small G (R.len x) := by
  obtain ⟨t,z,l,c,b⟩ := h.1
  exact c.mono (V.least z (by linarith) b)

theorem small.few (h : V.small G x) : V.few G x := holds_small h (V.nn x)

theorem few.shift (h : V.few G x) (j : D) : V.few G (R.msp x j) := by
  rw [few,V.shift]
  exact Holds.shift h (V.nn x) (V.int j) (V.nn j)

theorem few.jump (h : V.few G x) (l : R.le (R.succ u) x)
    (e : R.len (R.succ u) = R.succ (R.len u)) : V.few G u := by
  have w : V.small G (R.len u) := by
    have z := (V.order ..).mp (V.theory.len_mono l)
    rw [e,V.succ] at z
    exact h.length.mono (by linarith)
  have f := Holds.pure G (V.int _) w (V.nn _)
  rw [← V.boundary e,V.succ] at f
  have g : Holds G 1 := holds_small ((Modest.base _).mono G.one_n) zero_le_one
  simpa only [add_sub_cancel_right] using f.sub g zero_le_one

variable (V G)

def slim : Domain R where
  mem := V.few G
  zero := by
    apply small.few
    rw [small,V.zero]
    exact .zero _
  one := by
    apply small.few
    rw [small,V.one]
    exact (Modest.base _).mono G.one_n
  add := by
    intro x y hx hy
    rw [few,V.add]
    exact Holds.add hx hy
  mul := by
    intro x y hx hy
    rw [few,V.mul]
    exact Holds.mul hx hy (V.int _) (V.int _) (V.nn _) (V.nn _)
  diff := by
    rintro x _ z hx hy rfl
    have f : V.val z = V.val (R.add x z) - V.val x := by rw [V.add]; ring
    rw [few,f]
    exact Holds.sub hy hx (V.nn _)
  len := fun h => h.length.few
  half := fun {x} h => (V.half_shift x).symm ▸ h.shift _
  msp := fun h _ => h.shift _
  jump := fun h => h.jump

theorem slim_lengths : (V.slim G).Lengths :=
  fun h e => small.few (G := G) (V := V)
    ((few.length h).mono ((V.order ..).mp e))

end Rank.Face
