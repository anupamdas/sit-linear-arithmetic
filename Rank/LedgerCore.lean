import Rank.CheckRefute

/-! # Finite tables of labelled numbers for the short-proof obstruction -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {Γ : Frame}


abbrev MarksOn (m : Engine) := ℕ → m.X → Prop

def key (w z i : m.X) := entry z w (i+i)
def flagAt (w z i : m.X) := entry z w (i+i+1)
def has (n w z : m.X) : MarksOn m :=
  fun l x => ∃ i, i ≤ n ∧ key w z i = x ∧ flagAt w z i = (l:m.X)

abbrev Signal := ∀ m : Engine, MarksOn m → Prop
variable {n w z f g : Expression Γ}

theorem keyValue (b : Value Γ w) (c : Value Γ z) (u : Value Γ f) :
    Value Γ (fun m x => key (w m x) (z m x) (f m x)) :=
  c.entry b (u.add u)

theorem hasSigned (a : Range Γ n) (b : Value Γ w) (c : Value Γ z)
    (l : ℕ) (u : Value Γ f) :
    Signed Γ (fun m x => has (n m x) (w m x) (z m x) l (f m x)) := by
  let i := (Range.last (Γ := Γ)).toValue
  let p := c.pull .index
  let q := b.pull .index
  unfold has
  apply a.existsSigned
  exact ((keyValue q p i).eq (u.pull .index)).and
    ((p.entry q ((i.add i).add (Range.one _).toValue)).eq (numeral _ l).toValue)

/-- The table bounds and its storage are separate from logical closure. -/
structure Kit (Γ : Frame) (R : ∀ m : Engine, Γ.Args m → MarksOn m) : Prop where
  read : ∀ {f : Expression Γ} (l : ℕ), Value Γ f →
    Signed Γ (fun m x => R m x l (f m x))
  all : ∀ {U : ∀ m : Engine, Γ.Args m → m.X → Prop},
    (∀ {Δ : Frame} {p : Sub Δ Γ}, Slots Δ Γ p → ∀ {f : Expression Δ}, Value Δ f →
      Signed Δ (fun m x => U m (p m x) (f m x))) →
    Signed Γ (fun m x => ∀ y, R m x 0 y → U m x y)

variable {R : ∀ m : Engine, Γ.Args m → MarksOn m}

theorem kit_has (a : Range Γ n) (b : Value Γ w) (c : Value Γ z) :
    Kit Γ (fun m x => has (n m x) (w m x) (z m x)) where
  read := hasSigned a b c
  all := by
    intro U h
    let i := (Range.last (Γ := Γ)).toValue
    let p := c.pull .index
    let q := b.pull .index
    have e := (hasSigned (a.pull .index) q p 0 (keyValue q p i)).imp
      (h (here _).left (keyValue q p i))
    apply Signed.congr (a.allSigned (U := fun m x j =>
      has (n m x) (w m x) (z m x) 0 (key (w m x) (z m x) j) →
        U m x (key (w m x) (z m x) j)) e)
    intro m x
    refine ⟨?_,fun t i _ => t _⟩
    rintro t y ⟨i,u,rfl,v⟩
    exact t i u ⟨i,u,rfl,v⟩

theorem Slots.comp {Δ Ξ : Frame} {p : Sub Δ Γ} {q : Sub Ξ Δ}
    (a : Slots Δ Γ p) (b : Slots Ξ Δ q) :
    Slots Ξ Γ (fun m x => p m (q m x)) :=
  ⟨fun h => a.layout (b.layout h),fun f x => by rw [a.comm,b.comm],fun h => a.fits (b.fits h)⟩

def Packet (Γ : Frame) (R : ∀ m : Engine, Γ.Args m → MarksOn m) :=
  ∀ {Δ : Frame} {p : Sub Δ Γ}, Slots Δ Γ p → Kit Δ (fun m x => R m (p m x))

theorem packet (a : Range Γ n) (b : Value Γ w) (c : Value Γ z) :
    Packet Γ (fun m x => has (n m x) (w m x) (z m x)) :=
  fun t => kit_has (a.atSlots t) (b.atSlots t) (c.atSlots t)

theorem Packet.shift {Δ : Frame} {p : Sub Δ Γ} (a : Packet Γ R) (t : Slots Δ Γ p) :
    Packet Δ (fun m x => R m (p m x)) := fun u => a (t.comp u)

def Certified (P : Signal) :=
  ∀ {Γ : Frame} {R : ∀ m : Engine, Γ.Args m → MarksOn m}, Packet Γ R →
    Signed Γ (fun m x => P m (R m x))


end
end Rank.Gap.Check

