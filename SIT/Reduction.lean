import SIT.Numeral
import SIT.Diagonal
import SIT.Distribution
import SIT.Modal
import SIT.Combine

/-!
# Reduction to explicit arithmetization obligations

The four remaining arguments of `internal_sit` include derivations in H.
In particular `ReplayLoop` requires a bounded formula with proofs justifying
its use. An external transformation on Lean naturals does not fill this field.
-/
namespace SIT.Reduction

open Form Arithmetic Numeral Words Checker

/-- The variables 2 and 3 denote the formula and proof code. Variable 4
    is the argument of diagonalization. 0 and 1 are used by induction. -/
structure Presentation where
  check : Fm
  graph : Fm
  checkWF : check.WF
  checkFresh : ∀ i, i ≠ 2 → i ≠ 3 → check.Fresh i
  graphWF : graph.WF
  graphFresh : ∀ i, i ≠ 2 → i ≠ 4 → graph.Fresh i

namespace Presentation
variable (s : Presentation)

def diag : Diagonal.Data := ⟨2, 4, num, s.graph, ex 3 s.check⟩
abbrev box (A : Fm) := s.diag.box A
abbrev G := s.diag.fixed
def Con : Fm := neg (s.box bot)
def input (A : Fm) := conj (num 2 (code A)) s.check

theorem wellFormed : Diagonal.WellFormed s.diag where
  distinct := by change 2 ≠ 4; decide
  numWF := Numeral.wf
  numFresh := fun _ n _ h => Numeral.fresh n h
  prWF := s.checkWF
  prFresh j h := by
    by_cases hj : j = 3
    · exact Or.inl hj
    · exact Or.inr (s.checkFresh j h hj)
  graphWF := s.graphWF
  graphFresh := s.graphFresh

/-- Literal representability of the executable proof test, on each pair
    of standard numerals. This does not ask for a uniform truth predicate. -/
def Reflects : Prop :=
  ∀ p a : Nat, Provable base (imp (num 2 a) (imp (num 3 p)
    (if checkCode base p a then s.check else neg s.check)))

/-- Literal representability of the explicit word-prefix map. -/
def RepresentsDiagonal : Prop :=
  ∀ n : Nat, Provable base (imp (num 4 n)
    (iff s.graph (num 2 (s.diag.applyCode n))))

/-- Pointwise verification of proof combination in the object calculus.
    The equality guards supply independent arguments 4 and 5. -/
def Combines : Prop :=
  ∀ A B : Fm, Provable base (imp (s.input (imp A B))
    (imp (Distribution.copy 2 3 4 5 (num 2 (code A)) s.check) (s.box B)))

/-- The bounded invariant is only required for the one fixed sentence G. -/
abbrev ReplayLoop := Internal.Loop base (s.input s.G) (s.box (s.box s.G))

theorem check_correct (h : s.Reflects) (σ : Val) :
    sat σ s.check ↔ checkCode base (σ 3) (σ 2) = true := by
  have hv := provable_valid (h (σ 3) (σ 2)) σ
  simp only [sat, Numeral.sat_iff, forall_const] at hv
  cases he : checkCode base (σ 3) (σ 2) <;> simp [he,sat] at hv ⊢ <;> exact hv

/-- This guarantees that a presentation meeting the stated condition
    really speaks about proofs in this calculus, in the standard model. -/
theorem box_correct (h : s.Reflects) (A : Fm) (σ : Val) :
    sat σ (s.box A) ↔ Provable base A := by
  change sat σ (all 2 (imp (num 2 (code A)) (ex 3 s.check))) ↔ _
  simp only [sat, Numeral.sat_iff, set_self, sat_ex, s.check_correct h,
    set_other (by decide : 2 ≠ 3), provable_iff_code]
  simp

theorem d1 (h : s.Reflects) {A : Fm} (ha : Provable base A) :
    Provable base (s.box A) := by
  obtain ⟨p,hp⟩ := provable_iff_code.mp ha
  have hr := h p (code A)
  rw [if_pos hp] at hr
  let d := HProp.hilbertModal base Empty
  have hn := Provable.vac_of_fresh (b := base) (Numeral.wf 2 (code A))
    (Numeral.fresh _ (by decide : 3 ≠ 2))
  have he := d.chain (d.swap hr) (d.post (Internal.into_ex s.check 3) _)
  have hv := d.vac_imp hn (d.five 3 s.check.neg)
  exact Provable.gen 2 ((Internal.eliminate he hv).mp (Numeral.total 3 p))

theorem d2 (h : s.Combines) (A B : Fm) :
    Provable base (imp (s.box (imp A B)) (imp (s.box A) (s.box B))) := by
  have hb := s.wellFormed.box B
  exact Distribution.distribute (x := 2) (p := 3) (y := 4) (q := 5) (N := num 2 (code (imp A B)))
    (M := num 2 (code A)) (check := s.check) (C := s.box B) (by decide)
    (Numeral.wf _ _) (fun _ hn => Numeral.fresh _ hn)
    (Numeral.wf _ _) (fun _ hm => Numeral.fresh _ hm)
    s.checkWF s.checkFresh hb.1 hb.2 (Numeral.total _ _) (Numeral.total _ _) (h A B)

theorem d3_at_G (loop : s.ReplayLoop) :
    Provable base (imp (s.box s.G) (s.box (s.box s.G))) := by
  have hc := s.wellFormed.box (s.box s.G)
  exact Internal.open_box (num 2 (code s.G)) s.check 2 3 (Numeral.total _ _)
    (.vac_of_fresh (Numeral.wf _ _) (Numeral.fresh _ (by decide : 3 ≠ 2)))
    (.vac_of_fresh hc.1 (hc.2 _)) (.vac_of_fresh hc.1 (hc.2 _)) loop.run

theorem laws (h : s.RepresentsDiagonal) : Diagonal.Laws base s.diag :=
  .ofNumericGraph s.wellFormed h (Numeral.total 4)

theorem basis : Modal.Basis (@Provable Empty base) imp :=
  ⟨fun _ _ => .ax (.k _ _), fun _ _ _ => .ax (.s _ _ _), fun ha hab => hab.mp ha⟩

/-- A conditional Hilbert proof of □Con → □⊥ with ordinary negation in Con. -/
theorem internal_sit (checkLiterals : s.Reflects) (diagonal : s.RepresentsDiagonal)
    (combine : s.Combines) (loop : s.ReplayLoop) :
    Provable base (imp (s.box s.Con) (s.box bot)) := by
  have d := s.laws diagonal
  have m := Modal.sit basis bot s.box s.G (s.d1 checkLiterals) (s.d2 combine)
    d.forward d.reverse (s.d3_at_G loop)
  have hc : Provable base (imp s.Con (imp (s.box bot) bot)) := .absurd _ _
  exact basis.chain ((s.d2 combine _ _).mp (s.d1 checkLiterals hc)) m

theorem internal_sit_neg (checkLiterals : s.Reflects) (diagonal : s.RepresentsDiagonal)
    (combine : s.Combines) (loop : s.ReplayLoop) :
    Provable base (imp s.Con (neg (s.box s.Con))) :=
  (Provable.cp _ _).mp (s.internal_sit checkLiterals diagonal combine loop)

/-- A metatheoretic corollary, using soundness only after the internal proof. -/
theorem unprovable (checkLiterals : s.Reflects) (diagonal : s.RepresentsDiagonal)
    (combine : s.Combines) (loop : s.ReplayLoop) : ¬ Provable base s.Con := by
  intro hc
  have h := (s.internal_sit checkLiterals diagonal combine loop).mp (s.d1 checkLiterals hc)
  exact Arithmetic.consistent
    ((s.box_correct checkLiterals bot (fun _ => 0)).mp (provable_valid h _))

end Presentation
end SIT.Reduction
