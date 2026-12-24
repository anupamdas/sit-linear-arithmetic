import SIT.SharpSyntax
import SIT.SharpFunctional
import SIT.SharpMatrixLaws
import SIT.SharpCompact

/-!
# Concrete level-zero modal statements

The choice below has a specification on *every pair* of inputs of
*every* zero-level model. In particular it never uses the specification
of the old checker restricted to models of positive induction.
-/
namespace SIT.Sharp.Ordinary
open FragBuss FragModal Semantics Words Form
noncomputable section

def implementation : Representation Syntax.proof := Classical.choice Syntax.represents

abbrev checker := implementation.test
abbrev functional := implementation.functional
abbrev boxed := box checker
abbrev fixed := G checker
abbrev consistency := Con checker
abbrev goal := imp consistency (neg (boxed consistency))

theorem bounded : functional.bounded = true := implementation.bounded

theorem reads (m : World) (p a : m.D) :
    TestAt checker m.M p a ↔ Syntax.proof m p a := implementation.reads.test m p a

theorem structural {D : Type} {R : Ops D} (H : R.Models 0) (σ : Val D) :
    R.sat σ functional ↔ Syntax.proof (.ofModels H) (σ 0) (σ 1) :=
  (implementation.correct (.ofModels H)).2 σ

theorem agrees {D : Type} {R : Ops D} (H : R.Models 0) (σ τ : Val D)
    (hp : τ 0 = σ 3) (ha : τ 1 = σ 2) :
    R.graphs.sat σ checker.check ↔ R.sat τ functional :=
  implementation.agree (.ofModels H) σ τ hp ha

theorem standard (m : World) (p a : Nat) :
    TestAt checker m.M (m.R.emb p) (m.R.emb a) ↔ FragPositive.checkCode 0 p a = true :=
  (reads m _ _).trans (Syntax.standard m p a)

theorem d1 {A : Fm} (ha : T0.Proves A) : T0.Proves (boxed A) :=
  implementation.reads.d1 Syntax.standard ha

theorem d2 (A B : Fm) : T0.Proves (imp (boxed (imp A B)) (imp (boxed A) (boxed B))) :=
  implementation.reads.d2 Syntax.combine A B

theorem diagonal : T0.Proves (iff fixed (imp (boxed fixed) bot)) :=
  fixed_point checker

theorem consistent : ¬T0.Proves bot := FragPositive.consistent 0

theorem formula_iff :
    T0.Proves goal ↔ ∀ {D : Type} (R : Ops D), R.Models 0 → ∀ σ, R.sat σ implementation.sentence :=
  implementation.sentence_iff

/-- Statement of the required transformation, without the length requirement. -/
def Replay (A : Fm) :=
  ∀ (m : World) (p : m.R.Word),
    m.stream.accept (Matcher.labels Syntax.exam m) p (m.R.word (word A)) →
    ∃ q, m.stream.accept (Matcher.labels Syntax.exam m) q (m.R.word (word (boxed A)))

theorem d3_iff (A : Fm) :
    T0.Proves (imp (boxed A) (boxed (boxed A))) ↔ Replay A := by
  rw [implementation.reads.d3_iff]
  constructor
  · intro h m p hp
    obtain ⟨q,hq⟩ := h m p.code ((ordinary.at_formula m _ _).mpr ⟨p,rfl,hp⟩)
    obtain ⟨w,_,hw⟩ := (ordinary.at_formula m _ _).mp hq
    exact ⟨w,hw⟩
  · intro h m p hp
    obtain ⟨x,_,hx⟩ := (ordinary.at_formula m _ _).mp hp
    obtain ⟨w,hw⟩ := h m x hx
    exact ⟨_,(ordinary.at_formula m _ _).mpr ⟨w,rfl,hw⟩⟩

theorem sit_of_replay (r : Replay fixed) : T0.Proves goal :=
  implementation.reads.sit Syntax.standard Syntax.combine
    ((implementation.reads.d3_iff _).mp ((d3_iff _).mpr r))

def Linear (A : Fm) (rate : Nat) :=
  ∀ (m : World) (p : m.R.Word),
    m.stream.accept (Matcher.labels Syntax.exam m) p (m.R.word (word A)) →
    ∃ q : m.R.Word, m.O.le (m.O.len q.code) (m.O.mul (m.R.emb rate) (m.O.len p.code)) ∧
      m.stream.accept (Matcher.labels Syntax.exam m) q (m.R.word (word (boxed A)))

theorem polynomial_of_linear {A : Fm} {c : Nat} (h : Linear A c) :
    T0.Proves (UniformB.replaySentence checker A (2*c)) := by
  apply (implementation.reads.polynomial_iff _ _).mpr
  intro m p hp
  obtain ⟨x,rfl,hx⟩ := (ordinary.at_formula m _ _).mp hp
  obtain ⟨q,b,hq⟩ := h m x hx
  exact ⟨q.code,polynomial m.h _ _ b,(ordinary.at_formula m _ _).mpr ⟨q,rfl,hq⟩⟩

theorem sit_of_linear {c : Nat} (h : Linear fixed c) : T0.Proves goal :=
  implementation.reads.sit_of_polynomial Syntax.standard Syntax.combine (polynomial_of_linear h)

end
end SIT.Sharp.Ordinary
