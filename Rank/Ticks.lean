import Rank.Radii

/-!
# Unary names with arbitrary internal indices
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


def ticks (i : m.X) : T m := text (twoPow (4*i))
def var (i : m.X) := ticks i ⋄ tok m .v

theorem ticks_size (i : m.X) : size (ticks i) = i := by
  obtain ⟨w,h,z⟩ := from_code (level m) (twoPow_len (4*i))
  rw [ticks,← h,as_text,z]

theorem ticks_raw (i : m.X) : (ticks i).raw = (W0 m).R.emb 0 := by
  have e : (ticks i).code = twoPow (4*i) := by
    obtain ⟨w,h,_⟩ := from_code (level m) (twoPow_len (4*i))
    exact read_text ⟨w,h⟩
  rw [code_eq,ticks_size] at e
  rw [(W0 m).h.emb_zero]
  exact add_left_cancel (e.trans (add_zero _).symm)

theorem ticks_token (e : i < j) : m.lang.token (ticks j).code i .tick :=
  (At.whole _).ticks.mpr (ticks_raw j) i (nn i) (by change i < size _; rwa [ticks_size])

theorem var_size (i : m.X) : size (var i) = i+1 := by rw [var,cat,ticks_size,st]

theorem is_var (i : m.X) : (var i).isName := by
  apply (FragWord.Word.name_iff (W0 m).ind _).mpr
  have e : ticks i = (W0 m).R.ticks (ticks i) := RingOps.Word.ext rfl (ticks_raw i)
  exact ⟨ticks i,congrArg (· ⋄ tok m .v) e⟩

theorem letter_name (m : Engine) [Engine.Wide m] (i : ℕ) : (letter m i).isName :=
  FragWord.Word.var_name (W0 m).ind (W0 m).R i

theorem letter_size (m : Engine) [Engine.Wide m] (i : ℕ) : size (letter m i) = (i:m.X)+1 := by
  rw [letter,sw,varWord_length,SIT.varLen,Nat.cast_add,Nat.cast_one]

theorem var_nat (m : Engine) [Engine.Wide m] (i : ℕ) : var (i:m.X) = letter m i :=
  (name_size (is_var _) (letter_name m i)).mp ((var_size _).trans (letter_size m i).symm)

theorem var_eq : var i = var j ↔ i=j := by
  rw [← name_size (is_var _) (is_var _),var_size,var_size,add_left_inj]

theorem var_index (h : x.isName) : ∃ i, x = var i := by
  obtain ⟨a,rfl⟩ := (FragWord.Word.name_iff (W0 m).ind _).mp h
  refine ⟨size ((W0 m).R.ticks a), (name_size h (is_var _)).mp ?_⟩
  change size ((W0 m).R.ticks a ⋄ tok m .v) = _
  rw [cat,st,var_size]

theorem var_tick (e : i < j) : m.lang.token (var j).code i .tick :=
  (initial (show i < size (ticks j) by rwa [ticks_size]) _ _).mpr (ticks_token e)

theorem var_term (i : m.X) : m.lang.token (var i).code i .v := by
  have e := back (ticks i) (tok m .v)
  rw [ticks_size,← var,var_size] at e
  exact (At.one _ (by rw [var_size]; counting) .v).mpr e

theorem Band.var (g : Near r s i) : Band r (s+1) (Warp.var i) := by
  refine ⟨by rw [var_size]; exact g.add (.small _ le_rfl),?_⟩
  intro k l q
  rw [var_size,next_iff] at l
  rcases l.eq_or_lt with rfl | h
  · exact g.weaken le_self_add
  exact (q (var_tick h)).elim


end
end Rank.Warp

