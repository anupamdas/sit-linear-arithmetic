import Rank.Face

/-!
# An explicit sparse substructure of the printed arithmetic

Every bit change is controlled by finite sums of permitted positions.
The witnesses required for the original printed length formula are
included. This is a model theorem for the polynomial-induction calculus.
-/

namespace Rank.Face
open SIT SIT.FragBuss SIT.Sharp Blocks
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {R : Ops D} (V : Face A R) (G : Grid A) {x y j u m : D}

abbrev small (x : D) := Modest G.n (V.val x)
abbrev present (x : D) := G.Holds (V.val x)

variable {G V}

theorem present.length (h : V.present G x) : V.small G (R.len x) := by
  obtain ⟨t,z,l,c,b⟩ := h.1
  exact c.mono (V.least z (by linarith) b)

theorem small.kept (h : V.small G x) : V.present G x := G.holds_small h (V.nn x)

theorem small.length (h : V.small G x) : Modest G.L (V.val (R.len x)) := by
  obtain ⟨t,z,l,c,b⟩ := G.small_bound h
  exact c.mono (V.least z (by linarith) b)

theorem present.shift (h : V.present G x) (j : D) : V.present G (R.msp x j) := by
  rw [present,V.shift]
  exact Grid.Holds.shift h (V.nn x) (V.int j) (V.nn j)

theorem present.jump (h : V.present G x) (l : R.le (R.succ u) x)
    (e : R.len (R.succ u) = R.succ (R.len u)) : V.present G u := by
  have w : V.small G (R.len u) := by
    have z := (V.order ..).mp (V.theory.len_mono l)
    rw [e,V.succ] at z
    exact h.length.mono (by linarith)
  have f := Grid.Holds.pure G (V.int _) w (V.nn _)
  rw [← V.boundary e,V.succ] at f
  have g : G.Holds 1 := G.holds_small ((Modest.base _).mono G.one_n) zero_le_one
  simpa only [add_sub_cancel_right] using f.sub g zero_le_one

variable (V G)

def domain : Domain R where
  mem := V.present G
  zero := by
    apply small.kept
    rw [small,V.zero]
    exact .zero _
  one := by
    apply small.kept
    rw [small,V.one]
    exact (Modest.base _).mono G.one_n
  add := by
    intro x y hx hy
    rw [present,V.add]
    exact Grid.Holds.add hx hy
  mul := by
    intro x y hx hy
    rw [present,V.mul]
    exact Grid.Holds.mul hx hy (V.int _) (V.int _) (V.nn _) (V.nn _)
  diff := by
    rintro x _ z hx hy rfl
    have f : V.val z = V.val (R.add x z) - V.val x := by rw [V.add]; ring
    rw [present,f]
    exact Grid.Holds.sub hy hx (V.nn _)
  len := fun h => h.length.kept
  half := fun {x} h => (V.half_shift x).symm ▸ h.shift _
  msp := fun h _ => h.shift _
  jump := fun h => h.jump

theorem lengths : (V.domain G).Lengths :=
  fun h e => small.kept (G := G) (V := V)
    ((present.length h).mono ((V.order ..).mp e))

variable {V G}

theorem small.fits (h : V.small G (R.len x)) : G.Fits (V.val x) := by
  have c := h.add ((Modest.base G.n).mono G.one_n)
  have z := V.int (R.len x)
  refine ⟨_,A.add z A.one,by linarith [V.nn (R.len x)],c,(V.limit x).trans_le ?_⟩
  exact A.pmono z (A.add z A.one) (by linarith)

theorem from_bits {p : K → Prop} (f : V.small G (R.len x)) (a : G.Allowed p)
    (b : ∀ i, Bit R x i → p (V.val i)) : V.present G x := by
  have r : Modest G.L 1 := (Modest.base _).mono G.nl
  refine ⟨small.fits f,((Grid.Allowed.point (G := G) 0).union a).near r ?_⟩
  intro i h
  obtain ⟨u,l,rfl|g⟩ := h
  · exact ⟨0,.inl rfl,by rw [sub_self,abs_zero]; linarith⟩
  obtain ⟨j,rfl⟩ := V.full _ u l
  rcases A.seen u g with hz|hz
  · exact ⟨_,.inr (b j ((V.read_bit ..).mpr hz)),by rw [sub_self,abs_zero]; linarith⟩
  · rw [← V.succ] at hz
    refine ⟨_,.inr (b (R.succ j) ((V.read_bit ..).mpr hz)),?_⟩
    rw [V.succ,add_sub_cancel_left,abs_one]

theorem from_positions {p : K → Prop} (f : Modest G.n (V.val (R.len x)))
    (a : G.Allowed p) {r : K} (u : Modest G.L r)
    (b : ∀ i, Bit R x i → ∃ j, p j ∧ |j-V.val i| ≤ r) : V.present G x := by
  apply from_bits (p := fun s => ∃ j, p j ∧ |j-s| ≤ r) f _ b
  exact a.near u (fun _ e => e)

end Rank.Face
