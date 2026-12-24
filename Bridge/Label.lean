import Blocks.PindQuery
import Blocks.Interface
import SIT.SharpIntervalChecker
import SIT.SharpFrameSyntax

/-!
# Polynomial-induction Hilbert streams over models with sharp induction

The printed calculus uses polynomial induction. The arithmetic *examining*
the two streams can use successor induction.
-/
namespace SIT.Sharp.Recast
open Words FragCheck.Pattern Blocks.Parser Matcher
noncomputable section

def labels : Family := fun m =>
  ⟨(Syntax.exam m).form,fun a => run (Syntax.exam m) a (fun _ => m.R.word []) (queries .pind),
    (Syntax.exam m).name,m.R.word [.imp],m.R.word [.all]⟩

theorem anchor (m : World) : Blocks.Polynomial.Anchors m.R (labels m) := by
  have ok := Syntax.correct m
  refine ⟨ok.form,?_,ok.name,rfl,rfl⟩
  intro w n eq
  exact (Matcher.run_standard ok eq (σ := fun _ => pack [])
    (ρ := fun _ => m.R.word []) (fun _ => m.R.word_code []) (queries .pind)).trans
    (ordinary_iff _ _)

theorem accepts {a : Fm} {p : List Fm} (m : World)
    (e : Replay.Derivation Blocks.S [] (p ++ [a])) :
    m.stream.accept (labels m) (m.R.word (proofWord (p ++ [a]))) (m.R.word (word a)) :=
  ⟨Blocks.Polynomial.good_of_derivation m.R m.ind (anchor m) e,
    FragWord.word_clean m.R m.ind a, m.R.word (proofWord p),
    FragWord.proof_break m.R m.ind p,FragModal.word_snoc m.R m.ind p a⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem guarded_pin : guarded (queries .pind) = true := by decide

theorem defined : LocalDefined labels := by
  have h := Syntax.localTests
  refine ⟨h.form,?_,h.name,fun m Γ => WordDef.word m Γ [.imp],fun m Γ => WordDef.word m Γ [.all]⟩
  intro m Γ w hw
  exact h.run_def hw (ρ := fun _ _ => m.R.word []) (fun _ => WordDef.word m Γ [])
    (queries .pind) guarded_pin

def Good {m : World} (w : m.R.Word) := m.stream.good (m.stream.ok (labels m)) w

abbrev proof : Relation := ordinary labels

open FragDef
variable {m : World} {Γ : Ctx m.D} {p a : WFn m.h Γ}

theorem local_good (hp : Counted m Γ p) :
    Pred m.O Γ (fun x => m.stream.good (m.stream.ok (labels m)) (p x)) :=
  defined.good hp

theorem local_ok (hp : WordDef m Γ p) (ha : Counted m Γ a) :
    Pred m.O Γ (fun x => m.stream.ok (labels m) (p x) (a x)) :=
  defined.ok hp ha

theorem local_accept (hp : Counted m Γ p) (ha : WordDef m Γ a) :
    Pred m.O Γ (fun x => m.stream.accept (labels m) (p x) (a x)) :=
  defined.accept hp ha

theorem exact_ax {w : m.R.Word} : (labels m).ax w ↔
    FragCheck.Pattern.run hasWords (Sharp.Syntax.exam m) w (fun _ => m.R.word []) (queries .pind) :=
  run_eq _ _ _ _

end
end SIT.Sharp.Recast

