import Rank.ZeroFlags

/-!
# All slots in the exact logical, arithmetic and two induction queries
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U}


open Sharp.MatrixScan (WellBounds Absent)
open FragCheck.Pattern (test guarded)
open ModelSchema (Kind Query extend)

def Rating.exam (R : Rating h U) : Sharp.Matcher.Syntax (W h) :=
  ⟨Formed,(·.isName),fun a => Formed a ∧ WellBounds a ∧ Absent a ∧ R.val a true U.level⟩

theorem Parsed.matrix (p : Parsed R r w s x)
    (d : Within t s) (q : At w t y) : r.matrix U t ↔ R.exam.matrix y := by
  rw [Region.matrix,p.block.eq,all_cons,p.block.subform p.pos p.place p.form d q]
  apply and_congr_right
  intro f
  rw [all_cons,all_cons,all_cons,all_nil,and_true,
    (Print.flags ..).mp (p.flags d q f) true U.level le_rfl,q.well_bounds f.closedScan,q.absent]
  exact ⟨fun v => ⟨v.2.1,v.2.2,v.1⟩,fun v => ⟨v.2.2,v.1,v.2.1⟩⟩

theorem Parsed.kind (p : Parsed R r w s x)
    (d : Within t s) (q : At w t y) (k : Kind) :
    r.kind U t k ↔ test R.exam k y := by
  cases k
  · rw [Region.kind,p.block.eq]; exact q.name
  · exact p.block.subform p.pos p.place p.form d q
  · exact p.matrix d q

theorem Parsed.run (p : Parsed R r w s x)
    {ρ : ℕ → m.Pos} {σ : ℕ → Text h} (a : ∀ i, At w (ρ i) (σ i))
    {q : ModelSchema.Query} (v : guarded q = true) :
    r.run U s q ρ ↔ Sharp.Matcher.run R.exam x σ q := by
  induction q generalizing ρ σ with
  | bind k q ih =>
    rw [guarded,Bool.and_eq_true] at v
    rw [Region.run,p.block.eq,Sharp.Matcher.bind_occurs v.1]
    apply p.pos.part_iff
    intro t y d u
    rw [bothL,p.kind d u]
    apply and_congr_right
    intro _
    apply ih _ v.2
    intro j
    cases j
    · exact u
    · exact a _
  | either u t l r =>
    rw [guarded,Bool.and_eq_true] at v
    rw [Region.run,Sharp.Matcher.run,eitherL,l a v.1,r a v.2]
  | both u t l r =>
    rw [guarded,Bool.and_eq_true] at v
    rw [Region.run,Sharp.Matcher.run,bothL,l a v.1,r a v.2]
  | different i j =>
    rw [Region.run,Sharp.Matcher.run,p.block.eq,lneg,(a i).same (a j)]
  | matchWord e =>
    rw [Region.run,Sharp.Matcher.run,p.block.eq,p.pos.expr ρ σ a]
    exact eq_comm
  | basic =>
    rw [Region.run,Sharp.Matcher.run,p.block.eq,anyL]
    apply exists_congr
    intro B
    apply and_congr_right
    intro _
    rw [p.pos.literal,eq_comm]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem printed_query (U : Theory) : guarded (queries U) = true := by
  cases U
  · decide
  · exact FragCheck.Pattern.all_guarded

def Rating.axiomTest (R : Rating h U) (x : Text h) :=
  Sharp.Matcher.run R.exam x (fun _ => (W h).R.word []) (queries U)

theorem Parsed.axiomTest (p : Parsed R r w s x) :
    r.isAxiom U s ↔ R.axiomTest x := by
  obtain ⟨y,u⟩ := at_exists w (le_refl s.start) (p.pos.le.trans p.pos.bound)
  have eq : y = empty h := u.empty_iff.mp rfl
  subst y
  exact p.run (fun _ => u) (printed_query U)


end
end Rank.Print

