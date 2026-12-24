import Rank.Evaluate

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} 


theorem Local.first {A : Type} (m : Engine) [Variables m A] :
    m.Local (fun x : m.X × A => x.1) := (Local.id m).lift

def View (m : Engine) {A B : Type} [Variables m A] [Variables m B] (f : A → B) :=
  ∀ (Γ : Ctx m.X) (u : Γ.X → A), m.Env Γ u → m.Env Γ (fun x => f (u x))

theorem View.id {A : Type} (m : Engine) [Variables m A] :
    m.View (fun x : A => x) := fun _ _ k => k
theorem View.fst {A B C : Type} [Variables m A] [Variables m B] [Variables m C]
    {f : A → B × C} (h : m.View f) : m.View (fun x => (f x).1) :=
  fun Γ u k => (h Γ u k).1
theorem View.snd {A B C : Type} [Variables m A] [Variables m B] [Variables m C]
    {f : A → B × C} (h : m.View f) : m.View (fun x => (f x).2) :=
  fun Γ u k => (h Γ u k).2
theorem View.term {A : Type} [Variables m A] {f : A → m.X} (h : m.View f) : m.Local f :=
  ⟨[],fun Γ u _ k => h Γ u k⟩
theorem Local.project {A B : Type} [Variables m A] [Variables m B]
    {f : B → m.X} (h : m.Local f) {g : A → B} (k : m.View g) :
    m.Local (fun a => f (g a)) := by
  obtain ⟨s,h⟩ := h
  exact ⟨s,fun Γ u c e => h Γ _ c (k Γ u e)⟩

macro "view_only" : tactic => `(tactic|
  solve | repeat' first | exact View.id _ | apply View.fst | apply View.snd)

/-- Compositional sharp definability. Constant numbers in a formula
can be any fixed parameters of the model. -/
macro "scanning" : tactic => `(tactic|
  (repeat' first
    | assumption
    | exact Local.fixed _
    | exact Local.id _
    | exact Local.last _
    | exact Local.first _
    | exact Scan.prop _
    | apply Scan.and
    | apply Scan.or
    | apply Scan.iff
    | apply Scan.neg
    | apply Scan.imp
    | apply Local.bit
    | apply Local.lt
    | apply Local.le
    | apply Local.ne
    | apply Local.eq
    | apply Local.len
    | apply Local.half
    | apply Local.msp
    | apply Local.add
    | apply Local.mul
    | apply Local.ex
    | apply Local.all
    | (apply View.term; view_only)
    | apply Local.lift
    | apply Scan.lift))

example (a b : m.X) :
    m.Scan (fun x => x < a → m.R.len x ≤ 3*(a+b) + x) := by scanning

example (a b : m.X) :
    m.Scan (fun x => ∃ j, j ≤ m.R.len a ∧ m.R.len x ≤ 3*(a+b) + j ∧ Sharp.Bit m.R b j) := by
  scanning

theorem num_iff (x y : m.X) : m.lang.hasLength x y ↔ m.R.len x = 4*y+1 := by
  read_terms [Language.hasLength]

theorem Local.read {A : Type} [Variables m A] {p t i w v : A → m.X}
    (hp : m.Local p) (ht : m.Local t) (hi : m.Local i) (hw : m.Local w) (hv : m.Local v) :
    m.Scan (fun x => m.lang.read (p x) (t x) (i x) (w x) (v x)) := by
  read_all [Language.read]
  scanning


end
end Rank.Engine

