import Rank.Polarity

/-!
# Agreement with the entire ordinary positive-level proof algorithm
-/

namespace Rank.Positive

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Rank.Print
open scoped SIT.Sharp
open SIT.FragLengthGraph (lengthF)
noncomputable section
variable {M : FragTable.Model} {w x y z a b t : X M} {i k : ℕ} {e : Bool} {Γ : Ctx M.D}


open FragU.Checker
open FragCheck.Pattern (test expr)
open ModelSchema (extend)

theorem matrix (x : X M) (i : ℕ) :
    (rating M i).exam.matrix x ↔ FragCheck.Guarded.matrix M lengthF i x := by
  refine and_congr (form_iff x) ?_
  change Sharp.MatrixScan.WellBounds x ∧ Sharp.MatrixScan.Absent x ∧ pass x true i ↔
    Sharp.MatrixScan.WellBounds x ∧ Sharp.MatrixScan.Absent x ∧
      FragCheck.Guarded.holds M lengthF i true x
  exact ⟨fun y => ⟨y.1,y.2.1,y.2.2.2⟩,fun y => ⟨y.1,y.2.1,y.1,y.2.2⟩⟩

theorem expression (M : FragTable.Model) (ρ : ℕ → X M) (e : ModelSchema.Expr) :
    Sharp.Matcher.expr (W (H M)) ρ e =
      expr (FragBuss.positive (Nat.le_refl 1)) M.h.toGraphModel ρ e := by
  induction e with
  | arg | lit => rfl
  | tag d a ih =>
    rw [Sharp.Matcher.expr,expr,ih]
    rfl
  | cat a b ha hb => rw [Sharp.Matcher.expr,expr,ha,hb]

theorem match_iff (i : ℕ) (x : X M) (ρ : ℕ → X M) (q : ModelSchema.Query) :
    Sharp.Matcher.run (rating M i).exam x ρ q ↔
      run Blocks.base (tests lengthF i) M x ρ q := by
  induction q generalizing ρ with
  | bind k q ih =>
    refine exists_congr fun z => and_congr Iff.rfl (and_congr ?_ (ih (extend ρ z)))
    cases k
    · exact Iff.rfl
    · exact form_iff (M := M) z
    · exact matrix (M := M) z i
  | either p q l r => exact or_congr (l ρ) (r ρ)
  | both p q l r => exact and_congr (l ρ) (r ρ)
  | different | basic => rfl
  | matchWord e => rw [Sharp.Matcher.run,run,expression]

theorem labels_iff (M : FragTable.Model) (i : ℕ) :
    (rating M i).labels = labels Blocks.base (tests lengthF i) M := by
  have a : (rating M i).axiomTest =
      (fun x => run Blocks.base (tests lengthF i) M x (fun _ => M.R.word []) ModelSchema.axioms) :=
    funext fun x => propext (match_iff i x _ _)
  have f : (Formed (h := H M)) = F (M := M) :=
    funext fun x => propext (form_iff x)
  unfold Rating.labels
  rw [f,a]
  rfl

theorem positive_exact (M : FragTable.Model) (i : ℕ) (p a : M.D) :
    M.O.sat (Blocks.pair p a) (functional (.ind i)) ↔ FragU.Checker.check lengthF i M p a := by
  refine ((rating M i).exact p a).trans ?_
  unfold Rating.accepts
  rw [labels_iff]
  exact Iff.rfl

theorem read (hi : 1 ≤ i) :
    FragPresentation.Modal.Reads FragU.cleanLength hi (printed (.ind i)) := by
  intro D R K l σ
  exact ((reads (.ind i)) ⟨D,R,K.toBasic,l⟩ σ).trans
    ((positive_exact (FragCheck.Concrete.model K hi) i _ _).trans
      (FragU.Checker.check_eq K hi FragU.cleanLength l _ _))


end
end Rank.Positive

