import Bridge.BindSelect

/-! # Deterministic first matching guard, with a sharp reader -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open FragDef
noncomputable section
variable {m : World} {Γ : Ctx m.D} {t u : Tree} {l : List Tree}
    {B a b : m.R.Word} {ρ σ : Nat → m.R.Word}

def Select (B : m.R.Word) : List Tree → Tree → (Nat → m.R.Word) → m.R.Word → Prop
  | [] => fun _ _ _ => False
  | i::xs => fun j f a =>
    (i=j ∧ Matches B i f a) ∨ ((¬ ∃ f a, Matches B i f a) ∧ Select B xs j f a)

abbrev First (B : m.R.Word) := Select B patterns

omit [View] in
theorem Select.info (h : Select B l t ρ a) : t ∈ l ∧ Matches B t ρ a := by
  induction l with
  | nil => exact h.elim
  | cons i xs ih =>
    rcases h with ⟨rfl,g⟩|⟨_,h⟩
    · exact ⟨List.mem_cons_self ..,g⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩

omit [View] in
theorem First.mem (h : First B t ρ a) : t ∈ patterns := h.info.1
omit [View] in
theorem First.matches (h : First B t ρ a) : Matches B t ρ a := h.info.2

omit [View] in
theorem Select.single (h : Select B l t ρ a) (g : Select B l u σ b) : t = u := by
  induction l with
  | nil => exact h.elim
  | cons i xs ih =>
    rcases h with ⟨rfl,f⟩|⟨n,h⟩ <;> rcases g with ⟨rfl,k⟩|⟨o,g⟩
    · rfl
    · exact (o ⟨_,_,f⟩).elim
    · exact (n ⟨_,_,k⟩).elim
    exact ih h g

theorem First.unique (h : First B t ρ a) (g : First B u σ b) :
    t = u ∧ ρ = σ ∧ a = b := by
  cases h.single g
  exact ⟨rfl,h.info.2.unique h.info.1 g.info.2⟩

omit [View] in
theorem Select.exists (h : ∃ i ∈ l, ∃ f w, Matches B i f w) :
    ∃ i f w, Select B l i f w := by
  induction l with
  | nil => simp at h
  | cons i xs ih =>
    by_cases e : ∃ f w, Matches B i f w
    · obtain ⟨f,w,h⟩ := e
      exact ⟨i,f,w,Or.inl ⟨rfl,h⟩⟩
    obtain ⟨j,hj,k⟩ := h
    obtain ⟨j,f,w,g⟩ := ih ⟨j,(List.mem_cons.mp hj).resolve_left (by rintro rfl; exact e k),k⟩
    exact ⟨j,f,w,Or.inr ⟨e,g⟩⟩

omit [View] in
theorem First.exists (h : ∃ i ∈ patterns, ∃ f w, Matches B i f w) :
    ∃ i f w, First B i f w := Select.exists h

def Reads (m : World) (Γ : Ctx m.D) (l : List Tree)
    (Q : Γ.X → Tree → (Nat → m.R.Word) → m.R.Word → Prop) :=
  ∀ i ∈ l, ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
    ∀ {f : Δ.X → Nat → m.R.Word} {w : WFn m.h Δ},
    (∀ j, WordDef m Δ (fun y => f y j)) → WordDef m Δ w →
      Pred m.O Δ (fun y => Q (r y) i (f y) (w y))

theorem Select.bind {v : WFn m.h Γ} (hv : Counted m Γ v)
    {Q : Γ.X → Tree → (Nat → m.R.Word) → m.R.Word → Prop} (k : Reads m Γ l Q) :
    Pred m.O Γ (fun y => ∃ i f w, Select (v y) l i f w ∧ Q y i f w) := by
  induction l with
  | nil => exact (hv.toWordDef.eq hv.toWordDef).neg.congr (by simp [Select])
  | cons i xs ih =>
    have p := Matches.bind hv i (Q := fun y => Q y i) (k i (List.mem_cons_self ..))
    have n := (Matches.bind hv i (Q := fun _ _ w => w=w)
      (fun {_ _} _ {_ _} _ h => h.eq h)).neg
    refine (p.or (n.and (ih (fun j hj => k j (List.mem_cons_of_mem _ hj))))).congr ?_
    intro y
    simp only [and_true,Select]
    constructor
    · rintro (⟨f,w,h,t⟩|⟨e,j,f,w,h,t⟩)
      · exact ⟨i,_,_,.inl ⟨rfl,h⟩,t⟩
      exact ⟨j,_,_,.inr ⟨e,h⟩,t⟩
    · rintro ⟨j,f,w,⟨rfl,h⟩|⟨e,h⟩,t⟩
      · exact .inl ⟨_,_,h,t⟩
      exact .inr ⟨e,_,_,_,h,t⟩

theorem First.bind {v : WFn m.h Γ} (hv : Counted m Γ v)
    {Q : Γ.X → Tree → (Nat → m.R.Word) → m.R.Word → Prop} (k : Reads m Γ patterns Q) :
    Pred m.O Γ (fun y => ∃ i f w, First (v y) i f w ∧ Q y i f w) :=
  Select.bind hv k
end
end SIT.Sharp.Recast.Node.Bind
