import Rank.CheckGraphs

/-!
# Absoluteness at the intersection of the logarithmic stages
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ}


abbrev base (d : Outside) : Engine := ofSharp d.ambient
instance baseWide (d : Outside) : Engine.Wide (base d) where
  upper := d.all 0
  short x := by
    obtain ⟨y,t⟩ := d.log_surj x
    exact ⟨y,by change d.ambient.O.le x (d.ambient.O.len y); rw [t]; exact d.h.discrete.refl _⟩

def up (d : Outside) : (base d).X → Y d := fun x => x.val

theorem up_inj (d : Outside) : Function.Injective (up d) :=
  fun _ _ e => Subtype.ext e

theorem up_nat (d : Outside) (n : ℕ) : up d (n:(base d).X) = n := by
  induction n with
  | zero => rw [Nat.cast_zero,Nat.cast_zero]; rfl
  | succ n h =>
    rw [Nat.cast_succ,Nat.cast_succ,← h]
    rfl

theorem up_below {x : (base d).X} {y : Y d} (h : y ≤ up d x) :
    ∃ t, up d t=y :=
  ⟨⟨y,d.initial x.property h⟩,rfl⟩

theorem up_len {x : (base d).X} {y : Y d} (h : (outer d).R.len y ≤ up d x) :
    ∃ t, up d t=y := by
  have h' : (outer d).R.len y < (outer d).R.len (up d (twoPow x)) := by
    change (outer d).R.len y < up d ((base d).R.len (twoPow x))
    rw [twoPow_len]
    exact lt_of_le_of_lt h (lt_add_one _)
  exact up_below (lreflect (m := outer d) h').le

theorem up_sub (d : Outside) (x y : (base d).X) :
    up d (cutSub x y) = cutSub (up d x) (up d y) := by
  rw [eq_comm,cutSub_spec]
  rcases (cutSub_spec x y _).mp rfl with e|⟨e,r⟩
  · exact .inl (congrArg (up d) e)
  exact .inr ⟨e,congrArg (up d) r⟩

theorem Can.sub [Engine.Wide m] (h : Large s) {x y : m.X} (f : Fits s x) (g : Fits s y) :
    Can s (fun _ τ => τ (cutSub x y) = cutSub (τ x) (τ y)) := by
  rcases le_or_gt y x with e|e
  · exact (Can.add h g (f.mono (cutSub_le ..))).map fun _ τ v => by
      rw [cutSub_of_le e] at v
      exact ((cutSub_spec ..).mpr (.inl v.symm)).symm
  exact Can.both h (Can.lt h g e) (Can.zero h) fun _ τ v z => by
    rw [cutSub_of_lt e,cutSub_of_lt v,z]


end
end Rank.Gap.Check

