import Blocks.Arithmetic
import SIT.SharpLength

/-!
# Substructures of the smash-free functional language

A domain need not be initial. In addition to semiring and MSP closure
we use closure under differences and the individual binary boundaries
belonging to each member. The proof works over the basic axioms alone.
-/
namespace Blocks
open SIT SIT.Semantics SIT.FragBuss

structure Domain {D : Type} (R : Ops D) where
  mem : D → Prop
  zero : mem R.zero
  one : mem R.one
  add : ∀ {x y}, mem x → mem y → mem (R.add x y)
  mul : ∀ {x y}, mem x → mem y → mem (R.mul x y)
  diff : ∀ {x y z}, mem x → mem y → R.add x z = y → mem z
  len : ∀ {x}, mem x → mem (R.len x)
  half : ∀ {x}, mem x → mem (R.half x)
  msp : ∀ {x i}, mem x → mem i → mem (R.msp x i)
  jump : ∀ {x u}, mem x → R.le (R.succ u) x →
    R.len (R.succ u) = R.succ (R.len u) → mem u

namespace Domain
variable {D : Type} {R : Ops D} (U : Domain R)

abbrev El := {d : D // U.mem d}

def ops : Ops U.El where
  zero := ⟨_,U.zero⟩
  one := ⟨_,U.one⟩
  add x y := ⟨_,U.add x.2 y.2⟩
  mul x y := ⟨_,U.mul x.2 y.2⟩
  le x y := R.le x.val y.val
  len x := ⟨_,U.len x.2⟩
  half x := ⟨_,U.half x.2⟩
  msp x i := ⟨_,U.msp x.2 i.2⟩

instance inhabited : Inhabited U.El := ⟨U.ops.zero⟩

def Initial : Prop := ∀ {x y}, U.mem x → R.le y x → U.mem y
def Lengths : Prop := ∀ {x y}, U.mem x → R.le y (R.len x) → U.mem y

theorem lengths (i : U.Initial) : U.Lengths :=
  fun h => i (U.len h)

theorem discrete (h : R.Basic) : U.ops.Discrete where
  add_zero x := Subtype.ext (h.discrete.add_zero _)
  mul_zero x := Subtype.ext (h.discrete.mul_zero _)
  mul_one x := Subtype.ext (h.discrete.mul_one _)
  add_comm x y := Subtype.ext (h.discrete.add_comm _ _)
  mul_comm x y := Subtype.ext (h.discrete.mul_comm _ _)
  add_assoc x y z := Subtype.ext (h.discrete.add_assoc _ _ _)
  mul_assoc x y z := Subtype.ext (h.discrete.mul_assoc _ _ _)
  mul_add x y z := Subtype.ext (h.discrete.mul_add _ _ _)
  add_cancel := fun e => Subtype.ext
    (h.discrete.add_cancel (congrArg (fun t : U.El => t.val) e))
  one_ne_zero := fun e => h.discrete.one_ne_zero (congrArg (fun t : U.El => t.val) e)
  le_iff x y := by
    constructor
    · intro hx
      obtain ⟨z,hz⟩ := (h.discrete.le_iff x.val y.val).mp hx
      exact ⟨⟨z,U.diff x.2 y.2 hz⟩,Subtype.ext hz⟩
    · rintro ⟨z,hz⟩
      exact (h.discrete.le_iff _ _).mpr ⟨z.val,congrArg Subtype.val hz⟩
  antisymm := fun a b => Subtype.ext (h.discrete.antisymm a b)
  total x y := h.discrete.total _ _
  one_le := fun hx => h.discrete.one_le (fun e => hx (Subtype.ext e))

theorem shift (x y z : U.El) :
    U.ops.Shift x y z ↔ R.Shift x.val y.val z.val := by
  constructor
  · rintro (⟨⟨n,e,g⟩,hz⟩|⟨u,hs,hl,hb,hq,he⟩)
    · exact .inl ⟨⟨n.val,congrArg Subtype.val e,g⟩,congrArg Subtype.val hz⟩
    · exact .inr ⟨u.val,hs,congrArg Subtype.val hl,congrArg Subtype.val hb,hq,he⟩
  · rintro (⟨⟨n,rfl,g⟩,hz⟩|⟨u,hs,hl,hb,hq,he⟩)
    · exact .inl ⟨⟨_,rfl,g⟩,Subtype.ext hz⟩
    · exact .inr ⟨⟨u,U.jump x.2 hs (hb.trans (congrArg R.succ hl.symm))⟩,
        hs,Subtype.ext hl,Subtype.ext hb,hq,he⟩

theorem basic (h : R.Basic) : U.ops.Basic where
  discrete := U.discrete h
  msp_iff x y z := by rw [U.shift,h.msp_iff,Subtype.ext_iff]; rfl
  half_iff x y := by
    rw [Subtype.ext_iff,Subtype.ext_iff (a1 := U.ops.add x x),
      Subtype.ext_iff (a1 := U.ops.succ (U.ops.add x x))]
    exact h.half_iff _ _
  len_zero := Subtype.ext h.len_zero
  len_one := Subtype.ext h.len_one
  len_even x hn := Subtype.ext (h.len_even _ (fun e => hn (Subtype.ext e)))
  len_odd x := Subtype.ext (h.len_odd _)
  len_mono := fun e => h.len_mono e

def lift (σ : Val U.El) : Val D := fun i => (σ i).val

theorem lift_set (σ : Val U.El) (i : Nat) (x : U.El) :
    U.lift (set σ i x) = set (U.lift σ) i x.val := by
  funext y
  unfold lift Semantics.set
  split <;> rfl

theorem eval (σ : Val U.El) (t : Term) :
    (U.ops.eval σ t).val = R.eval (U.lift σ) t := by
  induction t with
  | var | zero | one => rfl
  | succ t ih | half t ih | len t ih =>
    simp only [Ops.eval,ops,Functional.Ops.succ] at *
    rw [ih]
  | add s t a b | mul s t a b | msp s t a b =>
    simp only [Ops.eval,ops] at *
    rw [a,b]

end Domain
end Blocks

