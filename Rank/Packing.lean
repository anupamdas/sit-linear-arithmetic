import Rank.Stretch

/-!
# A removable antecedent of exactly the required length
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


abbrev im (x y : T m) := tok m .imp ⋄ x ⋄ y
abbrev ng (x : T m) := tok m .neg ⋄ x
abbrev al (x y : T m) := tok m .all ⋄ x ⋄ y
abbrev bi (x y : T m) := tok m .iff ⋄ x ⋄ y
abbrev bd (x y z : T m) := tok m .bd ⋄ x ⋄ y ⋄ z
abbrev ze (x : T m) := tok m .zero ⋄ x
abbrev eqw (x y : T m) := tok m .eq ⋄ x ⋄ y
abbrev refl0 (m : Engine) [Engine.Wide m] := eqw (letter m 0) (letter m 0)
abbrev shield (j : m.X) := im (ze (var j)) (refl0 m)
abbrev pre (j : m.X) := tok m .imp ⋄ shield j

theorem size_refl (m : Engine) [Engine.Wide m] : size (refl0 m) = 3 := by
  rw [refl0,eqw,cat,cat,st,letter_size,Nat.cast_zero]; norm_num

theorem size_pre (j : m.X) : size (pre j) = j+7 := by
  simp only [pre,shield,im,ze,cat,letter_size,st,var_size,eqw,refl0,Nat.cast_zero]
  ring

theorem pre_band (e : Near r s j) : Band r (s+7) (pre j) := by
  refine ((Band.tag r .imp).join ((Band.tag r .imp).join
    (((Band.tag r .zero).join (Band.var e)).join (Band.length _ (size_refl m).le)))).weaken ?_
  counting

/-- Choose an index between one and two pages for the slack in a line. -/
def space (r n : m.X) := cutSub (quot n r * r + 2*r) n

theorem space_bounds (g : 0 < r) (n : m.X) :
    r < space r n ∧ space r n ≤ 2*r ∧ Mult r (space r n + n) := by
  obtain ⟨l,h⟩ := quot_bound n g
  rw [add_mul,one_mul] at h
  have k := cutSub_of_le (show n ≤ quot n r*r+2*r by counting)
  unfold space
  refine ⟨by counting,by counting,?_⟩
  rw [add_comm,k]
  exact ⟨quot n r+2,(add_mul ..).symm⟩

namespace Plan
variable (p : Plan m)

def slackIndex (i : m.X) (w : T m) := space p.r (i+7+size w)
def pad (i : m.X) (w : T m) := im (shield (p.slackIndex i w)) w

theorem pad_eq (i : m.X) (w : T m) :
    p.pad i w = pre (p.slackIndex i w) ⋄ w := (Sharp.assoc ..).symm

theorem pad_exact (i : m.X) (w : T m) : Mult p.r (i+size (p.pad i w)) := by
  have e := (space_bounds p.pos (i+7+size w)).2.2
  rw [p.pad_eq,cat,size_pre,slackIndex]
  convert e using 1
  ring

theorem big_index (i : m.X) (w : T m) : p.r < p.slackIndex i w :=
  (space_bounds p.pos _).1

theorem pad_size (i : m.X) (w : T m) : size (p.pad i w) ≤ 3*p.r+size w := by
  rw [p.pad_eq,cat,size_pre,slackIndex]
  have e : (7:m.X) < p.r := by simpa using p.high 7
  counting [(space_bounds p.pos (i+7+size w)).2.1]

theorem pad_align (w : T m) : Mult p.r (size (p.pad 0 w)) := by
  simpa using p.pad_exact 0 w

end Plan


end
end Rank.Warp

