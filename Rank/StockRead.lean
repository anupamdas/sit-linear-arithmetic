import Rank.StockPlan

/-! Row iteration, including positive levels and pairs of entries. -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {Γ : Frame} {s : m.X}

open Rank.Print Form

variable {n w z q s' b t f g : Expression Γ}


theorem flagValue (a : Value Γ w) (b : Value Γ z) (u : Value Γ f) :
    Value Γ (fun m x => flagAt (w m x) (z m x) (f m x)) :=
  b.entry a ((u.add u).add (Range.one Γ).toValue)

theorem onSigned (a : Range Γ n) (b : Value Γ w) (c : Value Γ z)
    (l : Value Γ f) (u : Value Γ g) :
    Signed Γ (fun m x => onShelf (n m x) (w m x) (z m x) (f m x) (g m x)) := by
  let i := (Range.last (Γ := Γ)).toValue
  let p := c.pull .index
  let r := b.pull .index
  unfold onShelf
  apply a.existsSigned
  exact ((keyValue r p i).eq (u.pull .index)).and ((flagValue r p i).eq (l.pull .index))

theorem rowEvery {U : ∀ m : Engine, Γ.Args m → m.X → Prop}
    (a : Range Γ n) (b : Value Γ w) (c : Value Γ z) (l : Value Γ f)
    (h : ∀ {Δ : Frame} {p : Sub Δ Γ}, Slots Δ Γ p → ∀ {g : Expression Δ},
      Value Δ g → Signed Δ (fun m x => U m (p m x) (g m x))) :
    Signed Γ (fun m x => ∀ y, onShelf (n m x) (w m x) (z m x) (f m x) y → U m x y) := by
  let i := (Range.last (Γ := Γ)).toValue
  let r := b.pull .index
  let p := c.pull .index
  apply Signed.congr (a.allSigned (U := fun m x j =>
    flagAt (w m x) (z m x) j = f m x → U m x (key (w m x) (z m x) j))
    (((flagValue r p i).eq (l.pull .index)).imp (h (here _).left (keyValue r p i))))
  intro m x
  refine ⟨?_,fun t i u v => t _ ⟨i,u,rfl,v⟩⟩
  rintro t y ⟨i,u,rfl,v⟩
  exact t i u v

theorem aboveEvery {U : ∀ m : Engine, Γ.Args m → m.X → m.X → Prop}
    (a : Range Γ n) (b : Value Γ w) (c : Value Γ z)
    (h : ∀ {Δ : Frame} {p : Sub Δ Γ}, Slots Δ Γ p → ∀ {f g : Expression Δ},
      Value Δ f → Value Δ g → Signed Δ (fun m x => U m (p m x) (f m x) (g m x))) :
    Signed Γ (fun m x => ∀ l y, onShelf (n m x) (w m x) (z m x) (l+1) y → U m x l y) := by
  let i := (Range.last (Γ := Γ)).toValue
  let r := b.pull .index
  let p := c.pull .index
  let l := flagValue r p i
  let one := (Range.one (Γ.pair .index)).toValue
  apply Signed.congr (a.allSigned (U := fun m x j =>
    let v := flagAt (w m x) (z m x) j
    v = cutSub v 1 + 1 → U m x (cutSub v 1) (key (w m x) (z m x) j))
    ((l.eq ((l.sub one).add one)).imp (h (here _).left (l.sub one) (keyValue r p i))))
  intro m x
  refine ⟨?_,fun t i u v => t _ _ ⟨i,u,rfl,v⟩⟩
  rintro t l y ⟨i,u,rfl,v⟩
  have g := t i u
  have e : cutSub (l+1) 1 = l := (cutSub_spec ..).mpr (.inl (add_comm _ _))
  simp only [v,e] at g
  exact g trivial

theorem doubleEvery {U : ∀ m : Engine, Γ.Args m → m.X → m.X → Prop}
    (a : Range Γ n)
    (h : ∀ {Δ : Frame} {p : Sub Δ Γ}, Slots Δ Γ p → ∀ {f g : Expression Δ},
      Value Δ f → Value Δ g → Signed Δ (fun m x => U m (p m x) (f m x) (g m x))) :
    Signed Γ (fun m x => ∀ i j, i ≤ n m x → j ≤ n m x → U m x i j) := by
  apply Signed.congr (a.allSigned (U := fun m x i => ∀ j, j ≤ n m x → U m x i j)
    ((a.pull .index).allSigned (Γ := Γ.pair .index) (U := fun m x j => U m x.1 x.2 j)
      (h (here _).left.left (Range.last.toValue.pull .index) Range.last.toValue)))
  intro m x
  exact ⟨fun p i j u v => p i u j v,fun p i u j v => p i j u v⟩

end
end Rank.Gap.Check
