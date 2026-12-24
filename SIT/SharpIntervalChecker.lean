import SIT.SharpWordProof
import SIT.SharpCountedSyntax
import SIT.SharpSyntax

/-!
# The same concrete ordinary checker on arbitrary intervals

The three count tapes are parameters of the test. They may be chosen
once for the entire ambient word by Counted.withWord. No new tapes are
needed to inspect the premises of a line or the slots of an axiom.
-/
namespace SIT.Sharp.Syntax
open FragLengthGraph Matcher FragDef

theorem localTests : LocalTests exam :=
  ⟨fun h => h.form,fun h => h.toWordDef.isName,fun h => Counted.matrix lengthF h⟩

theorem localDefined : LocalDefined (labels exam) := localTests.labels_def

variable {m : World} {Γ : Ctx m.D} {p a : WFn m.h Γ}

theorem local_ok (hp : WordDef m Γ p) (ha : Counted m Γ a) :
    Pred m.O Γ (fun x => m.stream.ok (labels exam m) (p x) (a x)) :=
  localDefined.ok hp ha

theorem local_good (hp : Counted m Γ p) :
    Pred m.O Γ (fun x => m.stream.good (m.stream.ok (labels exam m)) (p x)) :=
  localDefined.good hp

theorem local_accept (hp : Counted m Γ p) (ha : WordDef m Γ a) :
    Pred m.O Γ (fun x => m.stream.accept (labels exam m) (p x) (a x)) :=
  localDefined.accept hp ha

theorem local_proof (hp : Counted m Γ p) (ha : WordDef m Γ a) :
    Pred m.O Γ (fun x => proof m (p x).code (a x).code) := by
  refine (local_accept hp ha).congr ?_
  intro x
  constructor
  · exact fun h => ⟨_,_,rfl,rfl,h⟩
  · rintro ⟨u,v,eu,ev,h⟩
    rw [FragWord.Word.code_inj m.ind eu,FragWord.Word.code_inj m.ind ev] at h
    exact h

end SIT.Sharp.Syntax
