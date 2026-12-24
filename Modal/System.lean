import Mathlib.Order.Zorn
/-! # Classical modal calculi with no rule of replacement inside a box -/
namespace SIT.Modal

inductive Expr (α : Type)
  | var (i : ℕ)
  | falsity
  | neg (a : Expr α)
  | arr (a b : Expr α)
  | box (j : α) (a : Expr α)

variable {α : Type}
open Expr

structure Boolean (w : Expr α → Prop) : Prop where
  ff : ¬w falsity
  no : ∀ a, w (neg a) ↔ ¬w a
  arrow : ∀ a b, w (arr a b) ↔ (w a → w b)

def Taut (a : Expr α) := ∀ w, Boolean w → w a

inductive Derives (E : Expr α → Prop) : Expr α → Prop
  | pc {a} : Taut a → Derives E a
  | extra {a} : E a → Derives E a
  | mp {a b} : Derives E (arr a b) → Derives E a → Derives E b
  | nec {a} (j : α) : Derives E a → Derives E (box j a)

inductive Op | flat | seg
abbrev Form := Expr Op
abbrev Mono := Expr Unit

def dist (j : α) (a b : Expr α) :=
  arr (box j (arr a b)) (arr (box j a) (box j b))

inductive Both : Form → Prop
  | kd (a b) : Both (dist .seg a b)
  | inclusion (a) : Both (arr (box .flat a) (box .seg a))

abbrev L := Derives Both
abbrev N := Derives (fun _ : Mono => False)
abbrev K := Derives (fun c : Mono => ∃ a b, c = dist () a b)

def depth : Expr α → ℕ
  | var _ | falsity => 0
  | neg a => depth a
  | arr a b => max (depth a) (depth b)
  | box _ a => depth a + 1

structure Theory (g : Set Form) : Prop where
  thm : ∀ {a}, L a → a ∈ g
  mp : ∀ {a b}, arr a b ∈ g → a ∈ g → b ∈ g

namespace Theory
variable {g : Set Form} (t : Theory g) {a b c : Form}
include t

theorem add (a : Form) : Theory {b | arr a b ∈ g} := by
  constructor
  · intro b u
    apply t.mp (a := b) _ (t.thm u)
    exact t.thm (.pc fun w h => (h.arrow ..).mpr fun hb => (h.arrow ..).mpr fun _ => hb)
  · intro b c v u
    apply t.mp (a := arr a b) _ u
    apply t.mp (a := arr a (arr b c)) _ v
    exact t.thm (.pc fun w h => (h.arrow ..).mpr fun k => (h.arrow ..).mpr fun p =>
      (h.arrow ..).mpr fun q => (h.arrow ..).mp ((h.arrow ..).mp k q) ((h.arrow ..).mp p q))

theorem weak (a : Form) : g ⊆ {b | arr a b ∈ g} := by
  intro b m
  apply t.mp (a := b) _ m
  exact t.thm (.pc fun w h => (h.arrow ..).mpr fun hb => (h.arrow ..).mpr fun _ => hb)

theorem decide (_o : c ∉ g)
    (mx : ∀ {u}, Theory u → c ∉ u → g ⊆ u → u ⊆ g)
    (e : a ∉ g) : arr a c ∈ g := by
  by_contra v
  apply e
  apply mx (t.add a) v (t.weak a)
  exact t.thm (.pc fun _ h => (h.arrow ..).mpr id)

theorem boolean (o : c ∉ g)
    (mx : ∀ {u}, Theory u → c ∉ u → g ⊆ u → u ⊆ g) :
    Boolean (fun a => a ∈ g) := by
  have contra (a : Form) (p : a ∈ g) (q : neg a ∈ g) : False :=
    o (t.mp (t.mp (t.thm (.pc fun _ h => (h.arrow ..).mpr fun u =>
      (h.arrow ..).mpr fun v => ((h.no _).mp v u).elim)) p) q)
  have no (a : Form) : neg a ∈ g ↔ a ∉ g := by
    refine ⟨fun q p => contra a p q,fun p => ?_⟩
    by_contra q
    apply o
    apply t.mp _ (t.decide o mx q)
    apply t.mp _ (t.decide o mx p)
    exact t.thm (.pc fun w h => (h.arrow ..).mpr fun u => (h.arrow ..).mpr fun v =>
      Classical.byCases ((h.arrow ..).mp u) (fun n => (h.arrow ..).mp v ((h.no _).mpr n)))
  refine ⟨fun m => o (t.mp (t.thm (.pc fun _ h => (h.arrow ..).mpr fun x =>
    (h.ff x).elim)) m),no,?_⟩
  intro a b
  refine ⟨t.mp, fun k => ?_⟩
  by_cases v : a ∈ g
  · exact t.weak a (k v)
  · apply t.mp _ ((no a).mpr v)
    exact t.thm (.pc fun w h => (h.arrow ..).mpr fun u =>
      (h.arrow ..).mpr fun z => ((h.no _).mp u z).elim)
end Theory

structure World where
  carrier : Set Form
  theory : Theory carrier
  bool : Boolean (fun a => a ∈ carrier)

def World.has (w : World) (a : Form) : Prop := a ∈ w.carrier

theorem extend {g : Set Form} (t : Theory g) {c : Form} (o : c ∉ g) :
    ∃ w : World, g ⊆ w.carrier ∧ ¬ w.has c := by
  let U : Set (Set Form) := {u | Theory u ∧ c ∉ u}
  have chain : ∀ C ⊆ U, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ V ∈ U, ∀ u ∈ C, u ⊆ V := by
    intro C e r h
    obtain ⟨u,i⟩ := h
    refine ⟨⋃₀ C,⟨⟨fun {a} p => Set.mem_sUnion.mpr ⟨u,i,(e i).1.thm p⟩,?_⟩,
      fun f => ?_⟩,fun v j => Set.subset_sUnion_of_mem j⟩
    · intro a b p q
      obtain ⟨v,j,l⟩ := Set.mem_sUnion.mp p
      obtain ⟨z,k,m⟩ := Set.mem_sUnion.mp q
      rcases r.total j k with y|y
      · exact Set.mem_sUnion.mpr ⟨z,k,(e k).1.mp (y l) m⟩
      · exact Set.mem_sUnion.mpr ⟨v,j,(e j).1.mp l (y m)⟩
    · obtain ⟨v,j,l⟩ := Set.mem_sUnion.mp f
      exact (e j).2 l
  obtain ⟨v,b,⟨⟨h,p⟩,m⟩⟩ := zorn_subset_nonempty U chain g ⟨t,o⟩
  exact ⟨⟨v,h,h.boolean p (fun {_} l q a => m ⟨l,q⟩ a)⟩,b,p⟩

theorem every (a : Form) : (∀ w : World, w.has a) → L a := by
  intro h
  by_contra p
  have t : Theory {a | L a} := ⟨fun {_} v => v,fun {_ _} => Derives.mp⟩
  obtain ⟨w,_,v⟩ := extend (c := a) t p
  exact v (h w)

def Rel (w v : World) := ∀ a, w.has (box .seg a) → v.has a

theorem canonical (w : World) (a : Form) :
    w.has (box .seg a) ↔ ∀ v, Rel w v → v.has a := by
  refine ⟨fun h _ p => p a h,fun p => ?_⟩
  let g : Set Form := {b | w.has (box .seg b)}
  have t : Theory g := by
    constructor
    · exact fun {_} u => w.theory.thm (.nec Op.seg u)
    · exact fun {b c} u v => w.theory.mp (w.theory.mp (w.theory.thm (.extra (.kd b c))) u) v
  apply Classical.byContradiction
  intro q
  obtain ⟨v,e,r⟩ := extend (c := a) t q
  exact r (p v (fun _ h => e h))

end SIT.Modal
