import Rank.CheckLoops

/-!
# Large existential data with explicit length bounds
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ} {U : ∀ m : Engine, Γ.Args m → m.X → Prop}


theorem Positive.select (p : Positive _ (given U))
    (down : ∀ d x y, U (outer d) (Γ.map (up d) x) y → ∃ z, up d z=y)
    (size : ∀ {m : Engine} [Engine.Wide m] {s : m.X} {x y},
      Large s → Γ.within s x → U m x y → Fits s y) :
    Positive Γ (fun m x => ∃ y, U m x y) where
  defines := Reads.choose (B := .tape) (U := given U) (f := fun _ y => y) singleTape p.defines
  absolute := by
    intro d x
    constructor
    · rintro ⟨y,r⟩
      exact ⟨_,(p.absolute d (x,y)).mp r⟩
    rintro ⟨y,r⟩
    obtain ⟨z,rfl⟩ := down d x y r
    exact ⟨z,(p.absolute d (x,z)).mpr r⟩
  accept := by
    rintro m _ s x h e ⟨y,u⟩
    exact (p.accept (x := (x,y)) h ⟨e,size h e u⟩ u).map fun d τ v => ⟨τ y,v⟩

theorem Value.bounded (a : Value Γ f) :
    Signed (Γ.pair .tape) (given (fun m x y => y ≤ f m x)) :=
  (tape.atSlots (here (Γ.pair .tape)).right).le (a.pull .tape)

theorem Range.room (a : Range Γ f) :
    Signed (Γ.pair .tape) (given (fun m x y => m.R.len y ≤ f m x)) :=
  (tape.atSlots (here (Γ.pair .tape)).right).len.toValue.le (a.toValue.pull .tape)

theorem Value.ex (a : Value Γ f) (p : Positive _ (given U)) :
    Positive Γ (fun m x => ∃ y, y ≤ f m x ∧ U m x y) := by
  apply Positive.select (U := fun m x y => y ≤ f m x ∧ U m x y) (a.bounded.pro.and p)
  · intro d x y t
    apply up_below (x := f _ x)
    rw [a.restrict]
    exact t.1
  exact fun h e t => (a.fits h e).mono t.1

theorem Range.storage (a : Range Γ f) (p : Positive _ (given U)) :
    Positive Γ (fun m x => ∃ y, m.R.len y ≤ f m x ∧ U m x y) := by
  apply Positive.select (U := fun m x y => m.R.len y ≤ f m x ∧ U m x y) (a.room.pro.and p)
  · intro d x y t
    apply up_len (x := f _ x)
    rw [a.restrict]
    exact t.1
  exact fun h e t => (a.tiny h e).mono t.1

theorem Range.ex (a : Range Γ f) (p : Positive _ (loop U)) :
    Positive Γ (fun m x => ∃ y, y ≤ f m x ∧ U m x y) where
  defines := Reads.choose (B := .index) (U := loop (Γ := Γ) (fun m x y => y ≤ f m x ∧ U m x y))
    (f := fun _ y => y) singleIndex (a.bounded.pro.and p).defines
  absolute := by
    intro d x
    rw [← a.restrict]
    constructor
    · rintro ⟨y,t,r⟩
      exact ⟨up d y,t,(p.absolute d (x,y)).mp r⟩
    rintro ⟨y,t,r⟩
    obtain ⟨z,rfl⟩ := up_below t
    exact ⟨z,t,(p.absolute d (x,z)).mpr r⟩
  accept := by
    rintro m _ s x h e ⟨y,t,r⟩
    exact ((a.bounded.pro.and p).accept (x := (x,y)) h ⟨e,(a.tiny h e).mono t⟩
      ⟨t,r⟩).map fun d τ v => ⟨τ y,v⟩


end
end Rank.Gap.Check

