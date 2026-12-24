import Rank.UltraFilter
import Blocks.Cuts

/-! # Countable ultraproducts in the smash-free functional signature

The factors may be unrelated structures, and the inputs need not be standard.
The filter is the project’s free ultrafilter. No saturation hypothesis is needed.
-/

namespace SIT.Parikh
open Semantics FragBuss Rank.Ultra
noncomputable section

variable {p q : ℕ → Prop} {D : ℕ → Type}

theorem often_and : Often (fun i => p i ∧ q i) ↔ Often p ∧ Often q :=
  ⟨fun h => ⟨h.mono fun _ => And.left, h.mono fun _ => And.right⟩,
    fun h => h.1.inter h.2⟩

theorem often_or : Often (fun i => p i ∨ q i) ↔ Often p ∨ Often q := by
  constructor
  · intro h
    by_cases g : Often p
    · exact .inl g
    · exact .inr ((h.inter (Often.not_iff.mpr g)).mono fun _ e => e.1.resolve_left e.2)
  · rintro (h|h)
    · exact h.mono fun _ e => .inl e
    · exact h.mono fun _ e => .inr e

theorem often_bicond : Often (fun i => p i ↔ q i) ↔ (Often p ↔ Often q) := by
  refine ⟨Often.congr, fun h => ?_⟩
  exact ((Often.imp_iff.mpr h.mp).inter (Often.imp_iff.mpr h.mpr)).mono fun _ e => ⟨e.1,e.2⟩

abbrev Seq (D : ℕ → Type) := ∀ n : ℕ, D n

private def equivalent (D : ℕ → Type) : Setoid (Seq D) where
  r f g := Often (fun i => f i = g i)
  iseqv := ⟨fun _ => Often.all fun _ => rfl,
    fun h => Often.mono h fun _ e => e.symm,
    fun h g => Often.mono (Often.inter h g) fun _ e => e.1.trans e.2⟩

def Carrier (D : ℕ → Type) := Quotient (equivalent D)
def el (f : Seq D) : Carrier D := Quotient.mk _ f
def rep (x : Carrier D) : Seq D := Quotient.out (s := equivalent D) x

theorem el_rep (x : Carrier D) : el (rep x) = x := Quotient.out_eq (s := equivalent D) x
theorem el_eq {f g : Seq D} : el f = el g ↔ Often (fun i => f i = g i) :=
  ⟨fun h => Quotient.exact (s := equivalent D) h,fun h => Quotient.sound (s := equivalent D) h⟩
theorem rep_el (f : Seq D) : Often (fun i => rep (el f) i = f i) := el_eq.mp (el_rep _)

structure Family where
  base : ℕ → Type
  ops : (i : ℕ) → Ops (base i)

namespace Family
variable (F : Family)

abbrev E := Carrier F.base
abbrev Input := Seq F.base
abbrev Values := (i : ℕ) → Val (F.base i)

def apply1 (a : ∀ i, F.base i → F.base i) (x : F.E) := el (fun i => a i (rep x i))
def apply2 (a : ∀ i, F.base i → F.base i → F.base i) (x y : F.E) :=
  el (fun i => a i (rep x i) (rep y i))

def prod : Ops F.E where
  zero := el (fun i => (F.ops i).zero)
  one := el (fun i => (F.ops i).one)
  add := F.apply2 fun i => (F.ops i).add
  mul := F.apply2 fun i => (F.ops i).mul
  le x y := Often fun i => (F.ops i).le (rep x i) (rep y i)
  len := F.apply1 fun i => (F.ops i).len
  half := F.apply1 fun i => (F.ops i).half
  msp := F.apply2 fun i => (F.ops i).msp

theorem apply_unary (a : ∀ i, F.base i → F.base i) (f : F.Input) :
    F.apply1 a (el f) = el (fun i => a i (f i)) :=
  el_eq.mpr ((rep_el f).mono fun _ e => congrArg _ e)
theorem apply_binary (a : ∀ i, F.base i → F.base i → F.base i) (f g : F.Input) :
    F.apply2 a (el f) (el g) = el (fun i => a i (f i) (g i)) :=
  el_eq.mpr (((rep_el f).inter (rep_el g)).mono fun _ e => by rw [e.1,e.2])

theorem order (f g : F.Input) :
    F.prod.le (el f) (el g) ↔ Often (fun i => (F.ops i).le (f i) (g i)) :=
  Often.congr (((rep_el f).inter (rep_el g)).mono fun _ e => by rw [e.1,e.2])

theorem zero : F.prod.zero = el (fun i => (F.ops i).zero) := rfl
theorem one : F.prod.one = el (fun i => (F.ops i).one) := rfl
theorem add (f g : F.Input) :
    F.prod.add (el f) (el g) = el (fun i => (F.ops i).add (f i) (g i)) :=
  F.apply_binary (fun i => (F.ops i).add) f g
theorem mul (f g : F.Input) :
    F.prod.mul (el f) (el g) = el (fun i => (F.ops i).mul (f i) (g i)) :=
  F.apply_binary (fun i => (F.ops i).mul) f g
theorem len (f : F.Input) :
    F.prod.len (el f) = el (fun i => (F.ops i).len (f i)) :=
  F.apply_unary (fun i => (F.ops i).len) f
theorem half (f : F.Input) :
    F.prod.half (el f) = el (fun i => (F.ops i).half (f i)) :=
  F.apply_unary (fun i => (F.ops i).half) f
theorem msp (f g : F.Input) :
    F.prod.msp (el f) (el g) = el (fun i => (F.ops i).msp (f i) (g i)) :=
  F.apply_binary (fun i => (F.ops i).msp) f g
theorem succ (f : F.Input) :
    F.prod.succ (el f) = el (fun i => (F.ops i).succ (f i)) :=
  F.add f (fun i => (F.ops i).one)

def lift (σ : F.Values) : Val F.E := fun j => el (fun i => σ i j)
theorem lift_set (σ : F.Values) (j : ℕ) (f : F.Input) :
    set (F.lift σ) j (el f) = F.lift (fun i => set (σ i) j (f i)) := by
  funext k
  by_cases e : k = j <;> simp [lift,Semantics.set,e]

theorem forall_seq {a : F.E → Prop} : (∀ x, a x) ↔ ∀ f : F.Input, a (el f) :=
  ⟨fun h _ => h _,fun h x => (el_rep x) ▸ h (rep x)⟩

theorem exists_seq {a : F.E → Prop} : (∃ x, a x) ↔ ∃ f : F.Input, a (el f) :=
  ⟨fun ⟨x,h⟩ => ⟨rep x,by rwa [el_rep]⟩,fun ⟨f,h⟩ => ⟨el f,h⟩⟩

theorem often_all {a : (i : ℕ) → F.base i → Prop} :
    Often (fun i => ∀ x, a i x) ↔ ∀ f : F.Input, Often (fun i => a i (f i)) := by
  refine ⟨fun h f => h.mono fun i e => e (f i), fun h => ?_⟩
  have choice : ∀ i, ∃ k, a i k → ∀ x, a i x := by
    intro i
    by_cases b : ∀ x, a i x
    · exact ⟨(F.ops i).zero,fun _ => b⟩
    · obtain ⟨k,e⟩ := not_forall.mp b
      exact ⟨k,fun l => (e l).elim⟩
  exact (h (fun i => (choice i).choose)).mono (fun i => (choice i).choose_spec)

theorem often_ex {a : (i : ℕ) → F.base i → Prop} :
    Often (fun i => ∃ x, a i x) ↔ ∃ f : F.Input, Often (fun i => a i (f i)) := by
  apply not_iff_not.mp
  rw [← Often.not_iff,not_exists]
  simp only [not_exists,F.often_all,Often.not_iff]

theorem los_term (t : Term) (σ : F.Values) :
    F.prod.eval (F.lift σ) t = el (fun i => (F.ops i).eval (σ i) t) := by
  induction t with
  | var | zero | one => rfl
  | _ => simp only [Ops.eval, *,F.succ,F.len,F.half,F.add,F.mul,F.msp]

theorem los (a : Formula) (σ : F.Values) :
    F.prod.sat (F.lift σ) a ↔ Often (fun i => (F.ops i).sat (σ i) a) := by
  induction a generalizing σ with
  | eq | le => simp only [Ops.sat,F.los_term,F.order,el_eq]
  | neg a ha => simp only [Ops.sat,ha,Often.not_iff]
  | imp | iff => simp only [Ops.sat, *,Often.imp_iff,Often.not_iff,often_bicond]
  | all j a ha =>
    simp only [Ops.sat]
    rw [F.forall_seq,F.often_all]
    exact forall_congr' fun f => by rw [F.lift_set,ha]
  | ex j a ha =>
    simp only [Ops.sat]
    rw [F.exists_seq,F.often_ex]
    exact exists_congr fun f => by rw [F.lift_set,ha]
  | ball j t a ha =>
    simp only [Ops.sat]
    rw [F.forall_seq,F.often_all]
    exact forall_congr' fun f => by rw [F.lift_set,F.los_term,F.order,ha,Often.imp_iff]
  | bex j t a ha =>
    simp only [Ops.sat]
    rw [F.exists_seq,F.often_ex]
    exact exists_congr fun f => by rw [F.lift_set,F.los_term,F.order,ha,often_and]

end Family
end
end SIT.Parikh
