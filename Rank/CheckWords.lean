import Rank.CheckFunction

/-!
# Exact ordinary concatenation and bit fields in the certificate language
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ}


open Rank.Print

def factor (x : m.X) := maxLow x (cutSub (m.R.len x) 1)+1
def concatenate (x y : m.X) := cutSub x (factor x) + factor x * y
def field (z i w : m.X) :=
  cutSub (m.R.msp z i) (m.R.msp (m.R.msp z i) w * (maxLow z w+1))
def entry (z w i : m.X) := field z (i*w) w

theorem Value.factor (a : Value Γ f) : Value Γ (fun m x => Check.factor (f m x)) :=
  (a.maxLow (a.len.toValue.sub (Range.one Γ).toValue)).add (Range.one Γ).toValue

theorem Value.concatenate (a : Value Γ f) (b : Value Γ g) :
    Value Γ (fun m x => Check.concatenate (f m x) (g m x)) :=
  (a.sub a.factor).add (a.factor.mul b)

theorem Value.field {u : Expression Γ} (a : Value Γ f) (b : Value Γ g) (c : Value Γ u) :
    Value Γ (fun m x => Check.field (f m x) (g m x) (u m x)) :=
  (a.msp b).sub (((a.msp b).msp c).mul ((a.maxLow c).add (Range.one Γ).toValue))

theorem Value.entry {u : Expression Γ} (a : Value Γ f) (b : Value Γ g) (c : Value Γ u) :
    Value Γ (fun m x => Check.entry (f m x) (g m x) (u m x)) :=
  a.field (c.mul b) b

variable [Engine.Wide m]

theorem factor_word (w : T m) : factor w.code = w.scale := by
  have a := word_len w
  have b : 1 ≤ m.R.len w.code := by rw [a]; exact le_add_self
  have e := cutSub_of_le b
  obtain ⟨v,t,z⟩ := word_edge w
  rw [factor,maxLow_base (cutSub_le ..),show cutSub (m.R.len w.code) 1 = 4*size w by counting,
    (last2_spec ..).mpr t,z]

theorem join_code (x y : T m) : concatenate x.code y.code = (x ⋄ y).code := by
  rw [concatenate,factor_word,cat_eq]
  exact congrArg (· + _) ((cutSub_spec ..).mpr (.inl (word_code x).symm))

theorem field_slice (z i w : m.X) : Slice z i w (field z i w) := by
  have h := last2_is w
  have f : m.R.msp (m.R.msp z i) w * (maxLow z w+1) =
      m.R.msp (m.R.msp z i) w * (last2 w+1) := by
    rcases le_total w (m.R.len z) with g | g
    · rw [maxLow_base g]
    rw [cut ((lmono (show m.R.msp z i ≤ z from Blocks.Weak.msp_le m.basic ..)).trans g),
      zero_mul,zero_mul]
  obtain ⟨v,l,g⟩ := edge_remainder h (m.R.msp z i)
  rw [field,f,(cutSub_spec ..).mpr (.inl g.symm)]
  exact ⟨l,fun j t => (bit_shift z i j (short _)).symm.trans (low h t g)⟩

theorem entry_cell (z w i : m.X) : entry z w i = cell z w i :=
  (field_slice z (i*w) w).unique (cell_slice z w i)


end
end Rank.Gap.Check

