import Blocks.Products

/-!
# Shortening the logarithmic cut

In a polynomial-induction model each additive cut can be restricted to
its multiplicative stabilizer. Taking the logarithm of a multiplicative
cut gives an additive cut. One iteration already gives the domain needed
for the internal proof checker. Iteration also supplies the elementary
tower argument in the finite gap proof.
-/
namespace Blocks
open SIT SIT.FragBuss SIT.Semantics

namespace Weak
variable {D : Type} {R : Ops D} (b : R.Basic)
include b

theorem le_add (x y : D) : R.le x (R.add x y) :=
  (b.discrete.le_iff ..).mpr ⟨_,rfl⟩

theorem le_right (x y : D) : R.le y (R.add x y) :=
  (b.discrete.le_iff ..).mpr ⟨_,b.discrete.add_comm ..⟩

theorem add_mono {x y u v : D} (h : R.le x y) (g : R.le u v) :
    R.le (R.add x u) (R.add y v) := by
  apply b.discrete.trans ((b.discrete.add_le _ _ _).mp h)
  rw [b.discrete.add_comm y,b.discrete.add_comm y]
  exact (b.discrete.add_le _ _ _).mp g

theorem mul_mono {x y u v : D} (h : R.le x y) (g : R.le u v) :
    R.le (R.mul x u) (R.mul y v) :=
  b.discrete.trans (b.discrete.mul_mono _ h) (left_mono b y g)

theorem half_bound (x : D) : R.le (R.half x) x :=
  b.discrete.trans (le_add b _ _) (half_le b _)

theorem msp_le (x j : D) : R.le (R.msp x j) x := by
  rcases (b.msp_iff x j _).mpr rfl with ⟨_,e⟩|⟨u,_,_,_,l,_⟩
  · rw [e]; exact b.discrete.least _
  · have s := left_mono b (R.msp x j) (b.discrete.one_le (b.discrete.succ_ne_zero u))
    rw [b.discrete.mul_one] at s
    exact b.discrete.trans s l

end Weak

structure Cut {D : Type} (R : Ops D) where
  mem : D → Prop
  one : mem R.one
  initial : ∀ {a b}, mem a → R.le b a → mem b
  add : ∀ {a b}, mem a → mem b → mem (R.add a b)

namespace Cut
open Weak
variable {D : Type} {R : Ops D} (b : R.Basic) (h : PInduction R) (I : Cut R)
  {x y z : D}

def top (R : Ops D) : Cut R :=
  ⟨fun _ => True,trivial,fun _ _ => trivial,fun _ _ => trivial⟩

def Mult := ∀ {x y}, I.mem x → I.mem y → I.mem (R.mul x y)

def hasLength (x : D) := ∃ w, I.mem w ∧ R.le x (R.len w)

def stable (x : D) := I.mem x ∧ ∀ y, I.mem y → I.mem (R.mul x y)

def restrict : Cut R where
  mem := I.stable
  one := ⟨I.one,fun y hy => by rw [b.discrete.mul_comm,b.discrete.mul_one]; exact hy⟩
  initial := by
    intro x y hx hy
    exact ⟨I.initial hx.1 hy,fun z hz => I.initial (hx.2 z hz) (b.discrete.mul_mono _ hy)⟩
  add := by
    intro x y hx hy
    refine ⟨I.add hx.1 hy.1,?_⟩
    intro a ha
    rw [b.discrete.mul_comm,b.discrete.mul_add,b.discrete.mul_comm a x,b.discrete.mul_comm a y]
    exact I.add (hx.2 a ha) (hy.2 a ha)

theorem restrict_mult : (I.restrict b).Mult := by
  intro x y hx hy
  refine ⟨hx.2 y hy.1,?_⟩
  intro a ha
  rw [b.discrete.mul_assoc]
  exact hx.2 _ (hy.2 _ ha)

theorem succ (hx : I.mem x) : I.mem (R.succ x) := I.add hx I.one

def logarithm (g : I.Mult) : Cut R where
  mem := I.hasLength
  one := ⟨R.one,I.one,by rw [b.len_one]; exact b.discrete.refl _⟩
  initial := by
    rintro x y ⟨a,ha,hx⟩ e
    exact ⟨a,ha,b.discrete.trans e hx⟩
  add := by
    rintro x y ⟨u,hu,le⟩ ⟨v,hv,lt⟩
    let w := R.mul (R.succ u) (R.succ v)
    have hw : I.mem w := g (I.succ hu) (I.succ hv)
    refine ⟨R.add w w,I.add hw hw,?_⟩
    have un := b.discrete.succ_ne_zero u
    have vn := b.discrete.succ_ne_zero v
    rw [b.len_even _ (product_ne b un vn)]
    exact b.discrete.trans
      (add_mono b (b.discrete.trans le (b.len_mono (le_add b u R.one)))
        (b.discrete.trans lt (b.len_mono (le_add b v R.one)))) (lower b h un vn)

def shorten (g : I.Mult) := (I.logarithm b h g).restrict b

theorem shorten_mult (g : I.Mult) : (I.shorten b h g).Mult :=
  (I.logarithm b h g).restrict_mult b

theorem shorter (g : I.Mult) (hx : (I.shorten b h g).mem x) : I.mem x := by
  obtain ⟨a,ha,e⟩ := hx.1
  exact I.initial ha (b.discrete.trans e (len_le b h _))

def domain (g : I.Mult) : Domain R where
  mem := I.mem
  zero := I.initial I.one (b.discrete.least _)
  one := I.one
  add := I.add
  mul := g
  diff := by
    intro x y z _ hy e
    exact I.initial hy (e ▸ le_right b x z)
  len hx := I.initial hx (len_le b h _)
  half hx := I.initial hx (half_bound b _)
  msp hx _ := I.initial hx (msp_le b _ _)
  jump hx hz _ := I.initial hx (b.discrete.trans (le_add b _ R.one) hz)

theorem domain_initial (g : I.Mult) : (I.domain b h g).Initial :=
  fun hx hy => I.initial hx hy

def stages : Nat → {J : Cut R // J.Mult}
  | 0 => ⟨top R, fun _ _ => trivial⟩
  | i+1 =>
    let J := stages i
    ⟨J.1.shorten b h J.2,J.1.shorten_mult b h J.2⟩

theorem stage_subset (i : Nat) (x : D) (hx : (stages b h (i+1)).1.mem x) :
    (stages b h i).1.mem x :=
  (stages b h i).1.shorter b h (stages b h i).2 hx

theorem stage_length (i : Nat) (x : D) (hx : (stages b h (i+1)).1.mem x) :
    (stages b h i).1.hasLength x := hx.1

def J : Cut R := (stages b h 1).1

theorem J_mult : (J b h).Mult := (stages b h 1).2

theorem J_formula (x : D) :
    (J b h).mem x ↔ (∃ u, R.le x (R.len u)) ∧
      ∀ y, (∃ u, R.le y (R.len u)) → ∃ v, R.le (R.mul x y) (R.len v) := by
  change (∃ u, True ∧ R.le x (R.len u)) ∧ (∀ y, (∃ u, True ∧ R.le y (R.len u)) →
      ∃ v, True ∧ R.le (R.mul x y) (R.len v)) ↔ _
  simp

end Cut
end Blocks

