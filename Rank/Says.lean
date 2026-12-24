import Rank.Assigned

/-!
# The exposed separator spells exactly the original conclusion
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

theorem spells (b : s.stop ≤ m.R.len p) : s.spells p x ↔
    ∃ k, s.start+k = s.stop ∧ m.R.len x=4*k+1 ∧
      ∀ j, j < k → m.lang.sameDigit p (s.start+j) x j := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Span.spells,up b,Language.hasLength,Span.size]
  constructor
  · rintro ⟨k,l,e,t,g⟩
    exact ⟨k,e,t,(before (l.trans b) _).mp g⟩
  rintro ⟨k,l,t,g⟩
  have z := le_add_self.trans l.le
  exact ⟨k,z,l,t,(before (z.trans b) _).mpr g⟩

theorem ShiftDigit (b : m.lang.nibble p i t) (c : m.lang.nibble q j t) :
    m.lang.sameDigit p i x k ↔ m.lang.sameDigit q j x k := by
  obtain ⟨u,g,_⟩ := digit_and_slice x k
  rw [Print.same_iff b g,Print.same_iff c g]

theorem Ink.says (v' : Ink I J a n U) (d : s.stop < n) (e : Export I s x) :
    Export J (atOffset a s) x := by
  refine ⟨v'.line d e.line,(v'.mask _ d).mpr e.mark,?_⟩
  obtain ⟨k,l,t,g⟩ := (spells (d.le.trans v'.copy.lo)).mp e.spells
  have h : (atOffset a s).stop ≤ m.R.len J.p := (add_le_add_left d.le _).trans v'.copy.hi
  rw [spells h]
  refine ⟨k,(add_assoc ..).trans (congrArg (a+·) l),t,?_⟩
  intro j r
  have b : s.start+j < n := by counting
  obtain ⟨t,e⟩ := v'.copy.legal _ b
  change m.lang.sameDigit J.p (a+s.start+j) x j
  rw [add_assoc]
  exact (ShiftDigit e ((v'.copy.digits _ b _).mp e)).mp (g j r)

def Available (I : m.Source) (i x : m.X) := ∃ s : m.Pos, s.stop < i ∧ Export I s x

theorem Finishes.offered (f : Finishes I n x) : Available I n x := by
  obtain ⟨s,rfl,t⟩ := f
  exact ⟨s,lt_add_one _,t⟩

theorem Ink.available (v' : Ink I J a n U) (f : Available I n x)
    (l : a+n ≤ k) : Available J k x := by
  obtain ⟨s,d,t⟩ := f
  exact ⟨_,(add_lt_add_left d _).trans_le l,v'.says d t⟩

theorem Ink.finishes (v' : Ink I J a n U) (f : Finishes I n x) :
    Finishes J (a+n) x := by
  obtain ⟨s,rfl,t⟩ := f
  exact ⟨_,add_assoc ..,v'.says (lt_add_one _) t⟩

theorem borders (f : Finishes I n x) : Begin I.p n ∧ Print.Flag I n := by
  obtain ⟨s,rfl,t⟩ := f
  exact ⟨.inr ⟨_,rfl,(bare t.line).2.2.1⟩,.inr ⟨_,rfl,t.mark⟩⟩


end
end Rank.Engine

