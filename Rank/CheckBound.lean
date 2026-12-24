import Rank.CheckScheme

/-!
# The outer double-length bound and transfer to exponential arithmetic
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ} {U : ∀ m : Engine, Γ.Args m → m.X → Prop}


/-- The largest certificate may have exponentially many bits as a
function of the parameter. Every smaller field is checked by `Positive`. -/
def largeData (f : Expression Γ) (U : ∀ m : Engine, Γ.Args m → m.X → Prop) : Condition Γ :=
  fun m x => ∃ y, m.R.len (m.R.len y) ≤ f m x ∧ U m x y

def Linear (s x : m.X) := ∃ c : ℕ, x ≤ s*c

theorem Linear.mono {x y : m.X} (h : Linear s y) (a : x ≤ y) : Linear s x :=
  let ⟨c,t⟩ := h
  ⟨c,a.trans t⟩

theorem self_linear (s : m.X) : Linear s s := ⟨1,by rw [Nat.cast_one,mul_one]⟩

theorem Value.height (a : Value Γ f) :
    Signed (Γ.pair .tape) (given (fun m x y => m.R.len (m.R.len y) ≤ f m x)) :=
  (tape.atSlots (here (Γ.pair .tape)).right).len.toValue.len.toValue.le (a.pull .tape)

theorem large_reads (a : Value Γ f) (b : Positive _ (given U)) :
    Reads Γ (largeData f U) :=
  Reads.choose (B := .tape) (f := fun _ y => y)
    (U := given (Γ := Γ) (fun m x y => m.R.len (m.R.len y) ≤ f m x ∧ U m x y))
    singleTape (a.height.pro.and b).defines

theorem large_absolute (a : Value Γ f) (b : Positive _ (given U)) (d : Outside) (x) :
    largeData f U (base d) x ↔ largeData f U (outer d) (Γ.map (up d) x) := by
  have e := (a.height.pro.and b).absolute d
  constructor
  · rintro ⟨y,h⟩
    exact ⟨_,(e (x,y)).mp h⟩
  rintro ⟨y,h,q⟩
  rw [← a.restrict] at h
  obtain ⟨v,t⟩ := up_len h
  have g : (outer d).R.len y ≤ up d v := t.ge
  obtain ⟨z,rfl⟩ := up_len g
  rw [a.restrict] at h
  exact ⟨z,(e (x,z)).mpr ⟨h,q⟩⟩

theorem large_accept [Engine.Wide m] (a : Value Γ f) (b : Positive _ (given U))
    (h : Large s) {x} (u : Γ.within s x) (r : Linear s (f m x)) (t : largeData f U m x) :
    Can s (fun d τ => largeData f U (outer d) (Γ.map τ x)) := by
  obtain ⟨y,v,p⟩ := t
  have z : Fits s y := r.mono v
  exact ((a.height.pro.and b).accept h (x := (x,y)) ⟨u,z⟩ ⟨v,p⟩).map
    fun d τ g => ⟨τ y,g⟩


end
end Rank.Gap.Check

