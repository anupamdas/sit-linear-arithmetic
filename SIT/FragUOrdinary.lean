import SIT.FragUProof
import SIT.FragCheckUGuard

/-!
# Uniform proof checking at each standard level

One bounded functional definition suffices on all inputs and all models.
Its matrix scan recognizes the actual guarded rank test, and its literal
arithmetic axiom list is exactly the specified extension of the base.
-/
namespace SIT.FragU.Checker
open FragPresentation FragTable

theorem syntax_def (L : Fm) (i : Nat) : Tests (tests L i) :=
  ⟨fun hw => hw.form,fun hw => hw.isName,fun hw => hw.guardedMatrix L i⟩

theorem label_def (L : Fm) (i : Nat) : Defined (labels (extension L) (tests L i)) :=
  (syntax_def L i).labels_def (extension L)

theorem proof (L : Fm) (i : Nat) {Γ : Ctx} {p a : Fn Γ} (hp : Num Γ p) (ha : Num Γ a) :
    Pred Γ (fun m x => check L i m (p m x) (a m x)) :=
  (label_def L i).codes hp ha

noncomputable def graphTests (i : Nat) : Exam := fun m =>
  ⟨FragScan.Grammar.tallies.form m,fun w => w.isName,FragCheck.Fold.matrix m i⟩

theorem graph_syntax_def (i : Nat) : Tests (graphTests i) :=
  ⟨fun hw => hw.form,fun hw => hw.isName,fun hw => hw.graphMatrix i⟩

theorem graph_proof (i : Nat) {Γ : Ctx} {p a : Fn Γ} (hp : Num Γ p) (ha : Num Γ a) :
    Pred Γ (fun m x => codes (labels Arithmetic.base (graphTests i)) m (p m x) (a m x)) :=
  ((graph_syntax_def i).labels_def Arithmetic.base).codes hp ha

end SIT.FragU.Checker
