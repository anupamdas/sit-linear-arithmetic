import Rank.Engine

/-!
# Definability with arbitrary fixed parameters

Local denotes a term and Scan a sharp predicate. Both can use finite
sets of parameters, with no bound on those parameters. Each witness
supplies the original definability predicate after assigning parameters.
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} 


/-- Parameter lists are standard finite lists. Their entries need not
be standard. -/
def Contains (m : Engine) (Γ : Ctx m.X) (s : List m.X) : Prop :=
  ∀ x ∈ s, Num m.R Γ (fun _ => x)

theorem Contains.map {Γ Δ : Ctx m.X} {s : List m.X} {f : Δ.X → Γ.X}
    (h : m.Contains Γ s) (e : Ext Δ Γ f) : m.Contains Δ s :=
  fun x hx => (h x hx).lift e

theorem Contains.left {Γ : Ctx m.X} {s t : List m.X}
    (h : m.Contains Γ (s ++ t)) : m.Contains Γ s :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem Contains.right {Γ : Ctx m.X} {s t : List m.X}
    (h : m.Contains Γ (s ++ t)) : m.Contains Γ t :=
  fun x hx => h x (List.mem_append_right _ hx)

theorem realize (m : Engine) (s : List m.X) :
    ∃ (Γ : Ctx m.X) (σ : Val m.X) (x : Γ.X), Γ.sat σ x ∧ m.Contains Γ s := by
  induction s with
  | nil => exact ⟨_,_,_,Ctx.start m.R,by simp [Contains]⟩
  | cons x s ih =>
    obtain ⟨Γ,σ,y,h,c⟩ := ih
    refine ⟨_,_,_,Ctx.addSat h x,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|e
    · exact Num.param Γ m.R _
    · exact (c v e).lift (Γ.addExt x)

/-- Admissible environments for one number or for a product of numbers. -/
class Variables (m : Engine) (Y : Type) where
  ok (Γ : Ctx m.X) : (Γ.X → Y) → Prop
  ext : ∀ {Γ Δ : Ctx m.X} {r : Δ.X → Γ.X} {v}, Ext Δ Γ r →
    ok Γ v → ok Δ (fun x => v (r x))

abbrev Env (m : Engine) {Y : Type} [Variables m Y] := @Variables.ok m Y _

instance : Variables m m.X where
  ok := Num m.R
  ext r h := h.lift r

instance {Y Z : Type} [Variables m Y] [Variables m Z] : Variables m (Y × Z) where
  ok Γ v := m.Env Γ (fun x => (v x).1) ∧ m.Env Γ (fun x => (v x).2)
  ext r h := ⟨Variables.ext r h.1,Variables.ext r h.2⟩

variable {A B : Type} [Variables m A] [Variables m B]
  {f g : A → m.X} {p q : A → Prop}

def Local (m : Engine) {A : Type} [Variables m A] (f : A → m.X) :=
  ∃ s, ∀ (Γ : Ctx m.X) (u : Γ.X → A), m.Contains Γ s → m.Env Γ u →
    Num m.R Γ (fun x => f (u x))

def Scan (m : Engine) {A : Type} [Variables m A] (p : A → Prop) :=
  ∃ s, ∀ (Γ : Ctx m.X) (u : Γ.X → A), m.Contains Γ s → m.Env Γ u →
    Sharp.Pred m.R Γ (fun x => p (u x))

theorem Local.fixed (x : m.X) : m.Local (fun _ : A => x) :=
  ⟨[x],fun _ _ h _ => h x (by simp)⟩

theorem Local.id (m : Engine) : m.Local (fun x : m.X => x) :=
  ⟨[],fun _ _ _ h => h⟩

theorem Local.last (m : Engine) {A : Type} [Variables m A] :
    m.Local (fun x : A × m.X => x.2) := ⟨[],fun _ _ _ h => h.2⟩

theorem Local.lift (h : m.Local f) :
    m.Local (fun x : A × B => f x.1) := by
  obtain ⟨s,h⟩ := h
  exact ⟨s,fun Γ u c k => h Γ (fun x => (u x).1) c k.1⟩

theorem Scan.lift (h : m.Scan p) :
    m.Scan (fun x : A × B => p x.1) := by
  obtain ⟨s,h⟩ := h
  exact ⟨s,fun Γ u c k => h Γ (fun x => (u x).1) c k.1⟩

theorem Local.add (h : m.Local f) (j : m.Local g) :
    m.Local (fun x => f x + g x) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,j⟩ := j
  exact ⟨s++t,fun Γ u c k => (h Γ u c.left k).add (j Γ u c.right k)⟩

theorem Local.mul (h : m.Local f) (j : m.Local g) :
    m.Local (fun x => f x * g x) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,j⟩ := j
  exact ⟨s++t,fun Γ u c k => (h Γ u c.left k).mul (j Γ u c.right k)⟩

theorem Local.msp (h : m.Local f) (j : m.Local g) :
    m.Local (fun x => m.R.msp (f x) (g x)) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,j⟩ := j
  exact ⟨s++t,fun Γ u c k => (h Γ u c.left k).msp (j Γ u c.right k)⟩

theorem Local.len (h : m.Local f) : m.Local (fun x => m.R.len (f x)) := by
  obtain ⟨s,h⟩ := h
  exact ⟨s,fun Γ u c k => (h Γ u c k).len⟩

theorem Local.half (h : m.Local f) : m.Local (fun x => m.R.half (f x)) := by
  obtain ⟨s,h⟩ := h
  exact ⟨s,fun Γ u c k => (h Γ u c k).half⟩

theorem Local.le (h : m.Local f) (j : m.Local g) :
    m.Scan (fun x => f x ≤ g x) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,j⟩ := j
  exact ⟨s++t,fun Γ u c k => (h Γ u c.left k).leS (j Γ u c.right k)⟩

theorem Local.eq (h : m.Local f) (j : m.Local g) :
    m.Scan (fun x => f x = g x) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,j⟩ := j
  exact ⟨s++t,fun Γ u c k => (h Γ u c.left k).eqS (j Γ u c.right k)⟩

theorem Local.bit (h : m.Local f) (j : m.Local g) :
    m.Scan (fun x => Sharp.Bit m.R (f x) (g x)) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,j⟩ := j
  exact ⟨s++t,fun Γ u c k => Sharp.Bit.definable (h Γ u c.left k) (j Γ u c.right k)⟩


end
end Rank.Engine

