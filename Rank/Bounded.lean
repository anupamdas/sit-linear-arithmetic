import Rank.Algebraic

/-!
# Induction, minimization and comprehension for elementary relations
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {f g : A → m.X} {P Q : A → Prop} {k n l x y z i j : m.X}


theorem Dfn.split (p : m.E P) [d : DecidablePred P] (h : m.Dfn f) (k : m.Dfn g) :
    m.Dfn (fun x => if P x then f x else g x) := by
  apply Dfn.of_graph
  · intro b
    obtain ⟨u,q⟩ := h.estimate b
    obtain ⟨v,t⟩ := k.estimate b
    refine ⟨u+v,fun x e => ?_⟩
    split
    · exact (q _ e).trans le_self_add
    · exact (t _ e).trans le_add_self
  exact ((p.lift.and h.graph).or (p.neg.lift.and k.graph)).congr
    fun x => by by_cases e : P x.1 <;> simp [e]

variable [Wide m]
theorem Dfn.ex (h : m.Dfn f) {r : A → m.X → Prop}
    (j : m.E (fun x : A × m.X => r x.1 x.2)) :
    m.E (fun x => ∃ y, y ≤ f x ∧ r x y) := by
  intro b
  obtain ⟨v,hv⟩ := h.estimate b
  have k : m.Dfn (fun x : A × m.X => x.2) := (Part.id m).snd.term
  obtain ⟨p,g,d⟩ := E.some (v := v) (r := fun x y => y ≤ f x ∧ r x y)
    ((k.le h.lift).and j) b
  refine ⟨_,g,fun x c => (d x c).trans ?_⟩
  exact ⟨fun ⟨y,_,u⟩ => ⟨y,u⟩,fun ⟨y,l,u⟩ => ⟨y,l.trans (hv x c),l,u⟩⟩

theorem Dfn.all (h : m.Dfn f) {r : A → m.X → Prop}
    (j : m.E (fun x : A × m.X => r x.1 x.2)) :
    m.E (fun x => ∀ y, y ≤ f x → r x y) :=
  (h.ex (r := fun x y => ¬r x y) j.neg).neg.congr (fun _ => by simp)

theorem Dfn.ex_lt (h : m.Dfn f) {r : A → m.X → Prop}
    (j : m.E (fun x : A × m.X => r x.1 x.2)) :
    m.E (fun x => ∃ y, y < f x ∧ r x y) :=
  (h.ex (r := fun x y => y < f x ∧ r x y)
    ((((Part.id m).snd.term).lt h.lift).and j)).congr fun _ =>
      ⟨fun ⟨y,_,u⟩ => ⟨y,u⟩,fun ⟨y,l,u⟩ => ⟨y,l.le,l,u⟩⟩

theorem Dfn.all_lt (h : m.Dfn f) {r : A → m.X → Prop}
    (j : m.E (fun x : A × m.X => r x.1 x.2)) :
    m.E (fun x => ∀ y, y < f x → r x y) :=
  (h.ex_lt (r := fun x y => ¬r x y) j.neg).neg.congr (fun _ => by simp)

theorem E.up {r : m.X → Prop} (h : m.E r) (l : i ≤ n) (z : r i)
    (s : ∀ j, i ≤ j → j < n → r j → r (j+1)) : r n := by
  obtain ⟨p,h,d⟩ := h n
  exact (d _ (le_refl n)).mp (h.up (short n) l ((d _ l).mpr z) fun j e w t =>
    (d _ (step w)).mpr (s j e w ((d _ w.le).mp t)))

theorem E.strong {r : m.X → Prop} (h : m.E r)
    (s : ∀ j, j ≤ n → (∀ k, k < j → r k) → r j) : r n := by
  obtain ⟨p,h,d⟩ := h n
  exact (d _ (le_refl n)).mp (h.strong (short n) fun j e g =>
    (d _ e).mpr (s j e fun k l => (d _ (l.le.trans e)).mp (g k l)))

theorem E.least {r : m.X → Prop} (h : m.E r) (z : r n) :
    ∃ j, j ≤ n ∧ r j ∧ ∀ k, k < j → ¬r k := by
  obtain ⟨p,h,d⟩ := h n
  obtain ⟨j,l,v,g⟩ := h.least (short n) ((d _ (le_refl n)).mpr z)
  exact ⟨j,l,(d j l).mp v,fun k e t => g k e ((d _ (e.le.trans l)).mpr t)⟩

theorem E.bits {r : m.X → Prop} (h : m.E r) (n : m.X) :
    ∃ y : m.X, m.R.len y ≤ n ∧ ∀ i, i < n → (Sharp.Bit m.R y i ↔ r i) := by
  obtain ⟨p,h,d⟩ := h n
  obtain ⟨y,l,v⟩ := h.comp (level _) (short n)
  exact ⟨y,l,fun i hi => (v i hi).trans (d _ hi.le)⟩

macro "part_only" : tactic => `(tactic|
  solve | repeat' first | exact Part.id _ | apply Part.fst | apply Part.snd)

macro "elem_arith" : tactic => `(tactic|
  (repeat' first
    | assumption
    | exact Dfn.const _
    | exact (Scan.prop _).elem
    | apply E.and
    | apply E.or
    | apply E.iff
    | apply E.neg
    | apply E.imp
    | apply Dfn.bit
    | apply Dfn.lt
    | apply Dfn.le
    | apply Dfn.eq
    | apply Dfn.len
    | apply Dfn.half
    | apply Dfn.msp
    | apply Dfn.add
    | apply Dfn.mul
    | apply Dfn.ex
    | apply Dfn.all
    | apply Dfn.ex_lt
    | apply Dfn.all_lt
    | (apply Part.term; part_only)
    | apply Dfn.lift
    | apply E.lift))

example : m.E (fun u : m.X × m.X => ∃ j, j ≤ u.1 ∧ j+u.2=3*u.1) := by elem_arith


end
end Rank.Engine

