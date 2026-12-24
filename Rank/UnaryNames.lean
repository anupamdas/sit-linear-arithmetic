import Rank.LiteralTest

/-!
# Names of arbitrary unary index
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos}


theorem tick_digit (x : Text h) (g : x.raw = (W h).R.emb 0) (i : m.X) :
    Sharp.Digit (W h) x.raw i ((digit .tick : ℕ) : m.X) := by
  rw [g,← emb h]; exact Sharp.digit_ticks (W h) i

theorem At.ticks (a : At w s x) :
    (∀ i, s.start ≤ i → i < s.stop → m.lang.token w.code i .tick) ↔
      x.raw = (W h).R.emb 0 := by
  constructor
  · intro g
    have e : x = (W h).R.ticks x := by
      apply Sharp.digit_ext ((Sharp.size_eq x ((W h).R.ticks x)).mpr rfl)
      intro i l d p
      have u := g (s.start+i) le_self_add
        (lt_of_lt_of_eq (add_lt_add_left (show i < size x from l) _) a.end_eq)
      rw [token,a.raw l] at u
      rw [p.unique u]
      exact tick_digit _ rfl _
    exact congrArg RingOps.Word.raw e
  · intro f i l b
    obtain ⟨j,rfl⟩ := diff l
    have jx : j < size x := by counting [a.end_eq]
    rw [token,a.raw jx]
    exact tick_digit _ f _

theorem At.name_iff (a : At w s x) : s.name w.code ↔
    ∃ i, i < s.stop ∧ i+1 = s.stop ∧ s.start ≤ i ∧ m.lang.token w.code i .v ∧
      ∀ j, s.start ≤ j → j < i → m.lang.token w.code j .tick := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Span.name,Engine.inside a.cap,windowL]
  refine exists_congr (fun i => and_congr_right fun l => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_)
  exact ⟨fun e j r t => e j (t.le.trans (l.le.trans a.cap)) t r,fun e j _ t r => e j r t⟩

theorem At.name (a : At w s x) : s.name w.code ↔ x.isName := by
  rw [a.name_iff,FragWord.Word.name_iff (W h).ind]
  constructor
  · rintro ⟨i,l,b,g,d,z⟩
    obtain ⟨p,q,rfl,u,v⟩ := a.cut g l.le
    have e := u.ticks.mp z
    have ep : p = (W h).R.ticks p := RingOps.Word.ext rfl e
    have t := (At.one w (l.trans_le a.bound) .v).mp d
    rw [b] at t
    exact ⟨p,by rw [v.unique t]; exact congrArg (· ⋄ tag h .v) ep⟩
  · rintro ⟨p,rfl⟩
    change At w s ((W h).R.ticks p ⋄ tag h .v) at a
    obtain ⟨i,l,_,u,v⟩ := a.split
    have b : i+size (tag h .v) = s.stop := v.end_eq
    rw [st] at b
    refine ⟨i,by counting,b,l,(At.one w (lt_of_lt_of_le (by counting) a.bound) .v).mpr ?_,
      u.ticks.mpr rfl⟩
    rw [b]
    exact v

theorem name_size (a : x.isName) (b : y.isName) : size x = size y ↔ x = y := by
  refine ⟨fun g => ?_,by rintro rfl; rfl⟩
  have d := (Sharp.size_eq x y).mp g
  apply RingOps.Word.ext d
  have e := a.trans (d.trans b.symm)
  rw [mul,mul,emb,Nat.cast_ofNat] at e
  exact mul_right_cancel₀ (by norm_num : (16:m.X) ≠ 0) e

theorem At.eqName (a : At w s x) (b : At w t y) (p : x.isName) (q : y.isName) :
    s.eqSize t ↔ x=y := (a.eqSize b).trans (name_size p q)


end
end Rank.Print

