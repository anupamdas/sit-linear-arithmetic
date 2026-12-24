import Rank.Unique

/-!
# Producing the rank-zero tapes in arbitrary level-zero models
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U}


open Sharp.Grammar
open FragLengthGraph (lengthF)

def ZeroGood (x : Text h) := Sharp.Syntax.pass tallies lengthF x

theorem Atomic.quiet (a : Atomic x) : Sharp.Syntax.Quiet x := by
  cases a with
  | zero z =>
    exact (Sharp.Syntax.Quiet.tag _ (by decide) (by decide)).cat (.name z)
  | two p u v =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl <;>
      exact (Sharp.Syntax.Quiet.tag _ (by decide) (by decide)).cat
        ((Sharp.Syntax.Quiet.name u).cat (.name v))
  | three p u v w =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl <;>
      exact (Sharp.Syntax.Quiet.tag _ (by decide) (by decide)).cat
        ((Sharp.Syntax.Quiet.name u).cat ((Sharp.Syntax.Quiet.name v).cat (.name w)))

theorem zero_tape (w : Text h) :
    ∃ t, m.R.len t ≤ size w ∧ ∀ i, i < size w → (Sharp.Bit m.R t i ↔
      ∃ x, Sharp.Slice w i x ∧ Formed x ∧ ZeroGood x) := by
  apply Sharp.Counted.withWord (m := W h) (Ctx.start m.R) w
  intro Γ r _ σ y hy hw
  refine Sharp.bitComp h (G := fun _ i => ∃ x, Sharp.Slice w i x ∧ Formed x ∧ ZeroGood x)
    hy ?_ (width_le w)
  intro Δ v e i hi
  refine ((hw.lift e).subword (G := fun y l a _ =>
    size l = i y ∧ Formed a ∧ ZeroGood a) ?_).congr ?_
  · intro Θ u j l a r hl ha _
    exact (hl.toWordDef.size.eqS (hi.lift j)).and
      (ha.form.and (Sharp.Counted.pass_def lengthF ha))
  intro y
  constructor
  · rintro ⟨l,a,r,h',d,g⟩
    exact ⟨a,⟨l,r,h'.trans (Sharp.assoc ..),d⟩,g⟩
  · rintro ⟨a,⟨l,r,t,d⟩,g⟩
    exact ⟨l,a,r,t.trans (Sharp.assoc ..).symm,d,g⟩

/-- The old level-zero test works identically for the two induction
axioms. The query, of course, distinguishes the two step diagrams. -/
def zeroRating (h : m.Upper) (e : U.level = 0) : Rating h U where
  val x _ _ := ZeroGood x
  atom q _ _ _ := q.quiet.pass
  neg q _ _ _ := Sharp.Syntax.pass_neg q
  imp q t _ _ _ := Sharp.Syntax.pass_imp q t
  equiv q t _ _ _ := by
    refine (Sharp.Syntax.pass_equiv (L := lengthF) q t).trans ?_
    exact ⟨fun g => ⟨g,g.2,g.1⟩,And.left⟩
  bind n f _ _ _ := Sharp.Syntax.pass_all n f
  bd n t f s k l := by
    have u : k = 0 := Nat.eq_zero_of_le_zero (l.trans e.le)
    subst k
    have z : jump s 0 = 0 := by cases s <;> rfl
    exact iff_of_false (Sharp.Syntax.reject_bd (tallies.form_bd n t f)) (fun v => v.1 z)
  bits w _ _ _ := zero_tape w


end
end Rank.Print

