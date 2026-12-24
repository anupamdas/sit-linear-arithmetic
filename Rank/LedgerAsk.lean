import Rank.LedgerCore

/-! # The finite axiom query over the labelled universe -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {Γ : Frame}


open ModelSchema (Kind Query Expr extend)
variable {R : ∀ m : Engine, Γ.Args m → MarksOn m} {f g : Expression Γ}

def sticker : Kind → ℕ
  | .name => 1
  | .form => 2
  | .matrix => 3

def assemble (ρ : ℕ → m.X) : Expr → m.X
  | .arg i => ρ i
  | .lit ts => pack ts
  | .tag d a => concatenate (pack [d]) (assemble ρ a)
  | .cat a b => concatenate (assemble ρ a) (assemble ρ b)

def asks (L : MarksOn m) (x : m.X) (ρ : ℕ → m.X) : ModelSchema.Query → Prop
  | .bind k p => ∃ a, L 0 a ∧ a ≤ x ∧ L (sticker k) a ∧ asks L x (extend ρ a) p
  | .either p q => asks L x ρ p ∨ asks L x ρ q
  | .both p q => asks L x ρ p ∧ asks L x ρ q
  | .different i j => ρ i ≠ ρ j
  | .matchWord e => assemble ρ e = x
  | .basic => ∃ a ∈ Sharp.T0.axioms, (code a : m.X) = x

theorem Packet.ex {U : ∀ m : Engine, Γ.Args m → m.X → Prop} (t : Packet Γ R)
    (h : ∀ {Δ : Frame} {p : Sub Δ Γ}, Slots Δ Γ p → ∀ {f : Expression Δ}, Value Δ f →
      Signed Δ (fun m x => U m (p m x) (f m x))) :
    Signed Γ (fun m x => ∃ y, R m x 0 y ∧ U m x y) :=
  ((t (here Γ)).all (U := fun m x y => ¬ U m x y) (by intro Δ p u f b; exact (h u b).neg)).neg.congr
    (by simp)

theorem Signed.someOf {I : Type} {V : I → Condition Γ} (l : List I)
    (p : ∀ i ∈ l, Signed Γ (V i)) :
    Signed Γ (fun m x => ∃ i ∈ l, V i m x) :=
  (Signed.every (R := fun i m x => ¬V i m x) l (fun i a => (p i a).neg)).neg.congr (by simp)

abbrev Inputs (Γ : Frame) := ∀ m : Engine, Γ.Args m → ℕ → m.X

theorem assembled {ρ : Inputs Γ} (h : ∀ i, Value Γ (fun m x => ρ m x i)) (e : Expr) :
    Value Γ (fun m x => assemble (ρ m x) e) := by
  induction e with
  | arg i => exact h i
  | lit ts => exact (numeral Γ (pack ts)).toValue
  | tag d _ ih => exact (numeral Γ (pack [d])).toValue.concatenate ih
  | cat _ _ u v => exact u.concatenate v

theorem askSigned {ρ : Inputs Γ} (t : Packet Γ R) (a : Value Γ f)
    (h : ∀ i, Value Γ (fun m x => ρ m x i)) (q : ModelSchema.Query) :
    Signed Γ (fun m x => asks (R m x) (f m x) (ρ m x) q) := by
  induction q generalizing Γ with
  | bind k q ih =>
    simp only [asks]
    apply t.ex
    intro Δ p r b g
    apply (g.le (a.atSlots r)).and
    apply ((t r).read (sticker k) g).and
    apply ih (ρ := fun m x => extend (ρ m (p m x)) (b m x)) (t.shift r) (a.atSlots r)
    rintro (_|i)
    · exact g
    exact (h i).atSlots r
  | either _ _ u v => exact (u t a h).or (v t a h)
  | both _ _ u v => exact (u t a h).and (v t a h)
  | different i j => exact (h i).ne (h j)
  | matchWord e => exact (assembled h e).eq a
  | basic =>
    exact Signed.someOf (V := fun A m x => (code A : m.X) = f m x) Sharp.T0.axioms
      (fun A _ => (numeral Γ (code A)).toValue.eq a)

def axiomLaw : Signal := fun _ L => ∀ x, L 0 x → L 2 x →
  asks L x (fun _ => pack []) (queries .pind) → L 4 x

theorem axiomCertified : Certified axiomLaw := by
  intro Γ R t
  apply (t (here Γ)).all
  intro Δ p e x a
  exact ((t e).read 2 a).imp ((askSigned (ρ := fun _ _ _ => pack []) (t.shift e) a
    (fun _ => (numeral Δ (pack [])).toValue) _).imp ((t e).read 4 a))

end
end Rank.Gap.Check

