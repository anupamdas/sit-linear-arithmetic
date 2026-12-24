import SIT.SharpGraph

/-!
# Modal laws for a proof checker defined on the full zero-level class

No assumption about the choice-selected positive-level test enters a
derivation. The role of standard code agreement is limited to D1.
The combination and replay statements quantify over arbitrary codes.
-/
namespace SIT.Sharp
open FragBuss FragModal Semantics Form Words Fixed
noncomputable section

abbrev box (t : Graph.Test) := (withChecker t).box
abbrev G (t : Graph.Test) := (withChecker t).G
abbrev Con (t : Graph.Test) := (withChecker t).Con

def StandardCodes (P : Relation) :=
  ∀ (m : World) (p a : Nat), P m (m.R.emb p) (m.R.emb a) ↔
    FragPositive.checkCode 0 p a = true

def Accept (P : Relation) (m : World) (p : m.D) (A : Fm) :=
  P m p (m.R.emb (code A))

def Combine (P : Relation) :=
  ∀ (m : World) (A B : Fm) (p q : m.D),
    Accept P m p (imp A B) → Accept P m q A → ∃ r, Accept P m r B

def ReplayAt (P : Relation) (t : Graph.Test) (A : Fm) :=
  ∀ (m : World) (p : m.D), Accept P m p A → ∃ q, Accept P m q (box t A)

def PolynomialAt (P : Relation) (t : Graph.Test) (A : Fm) (d : Nat) :=
  ∀ (m : World) (p : m.D), Accept P m p A →
    ∃ q, m.O.le q (power m.R (m.R.addFn p (m.R.emb 2)) d) ∧ Accept P m q (box t A)

variable {P : Relation} {A : Fm} {t : Graph.Test} {d : Nat}

theorem PolynomialAt.replay (h : PolynomialAt P t A d) : ReplayAt P t A := by
  intro m p hp
  obtain ⟨q,_,hq⟩ := h m p hp
  exact ⟨q,hq⟩

theorem fixed_point (t : Graph.Test) : T0.Proves (iff (G t) (imp (box t (G t)) bot)) :=
  FragModal.fixed_point T0 t

namespace Exact
variable (reads : Exact P t.check)
include reads

theorem test (m : World) (p a : m.D) : TestAt t m.M p a ↔ P m p a := by
  let σ : Val m.D := fun j => if j = 3 then p else a
  exact (sat_test t m.M σ).symm.trans (reads m σ)

theorem certified (m : World) (p : m.D) (A : Fm) :
    Certified m.R.toStandard t p A ↔ Accept P m p A :=
  reads.test m p (m.R.emb (code A))

theorem boxed (m : World) (σ : Val m.D) (A : Fm) :
    m.M.sat σ (box t A) ↔ ∃ p, Accept P m p A :=
  (sat_box m.R.toStandard t A σ).trans (exists_congr fun p => reads.certified m p A)

theorem d1 (std : StandardCodes P) (p : T0.Proves A) : T0.Proves (box t A) := by
  obtain ⟨q,hq⟩ := (FragPositive.check_iff A).mp p
  apply (World.equivalent ((withChecker t).wellFormed.box A).1).mpr
  intro m σ
  exact (reads.boxed m σ A).mpr ⟨m.R.emb q,(std m q _).mpr hq⟩

theorem d2_iff :
    (∀ A B : Fm, T0.Proves (imp (box t (imp A B)) (imp (box t A) (box t B)))) ↔
      Combine P := by
  have wf := (withChecker t).wellFormed
  have rule (A B : Fm) : (imp (box t (imp A B)) (imp (box t A) (box t B))).WF :=
    ⟨(wf.box _).1,(wf.box _).1,(wf.box _).1⟩
  constructor
  · intro h m A B p q hp hq
    have u := (World.equivalent (rule A B)).mp (h A B) m (fun _ => m.O.zero)
    rw [Str.sat,Str.sat,reads.boxed,reads.boxed,reads.boxed] at u
    exact u ⟨p,hp⟩ ⟨q,hq⟩
  · intro h A B
    apply (World.equivalent (rule A B)).mpr
    intro m σ
    rw [Str.sat,Str.sat,reads.boxed,reads.boxed,reads.boxed]
    exact fun ⟨p,hp⟩ ⟨q,hq⟩ => h m A B p q hp hq

theorem d2 (cmb : Combine P) (A B : Fm) :
    T0.Proves (imp (box t (imp A B)) (imp (box t A) (box t B))) :=
  reads.d2_iff.mpr cmb A B

theorem d3_iff (A : Fm) :
    T0.Proves (imp (box t A) (box t (box t A))) ↔ ReplayAt P t A := by
  have wf := (withChecker t).wellFormed
  have rule : (imp (box t A) (box t (box t A))).WF := ⟨(wf.box _).1,(wf.box _).1⟩
  rw [World.equivalent rule]
  constructor
  · intro h m p hp
    have g := h m (fun _ => m.O.zero)
    rw [Str.sat,reads.boxed,reads.boxed] at g
    exact g ⟨p,hp⟩
  · intro h m σ
    rw [Str.sat,reads.boxed,reads.boxed]
    exact fun ⟨p,hp⟩ => h m p hp

theorem polynomial_iff (A : Fm) (d : Nat) :
    T0.Proves (UniformB.replaySentence t A d) ↔ PolynomialAt P t A d := by
  rw [World.equivalent (UniformB.replaySentence_wf t A d)]
  constructor
  · intro h m p hp
    have f := (sat_replay t m.R A d _).mp (h m (fun _ => m.O.zero))
    obtain ⟨q,hq,g⟩ := f p ((reads.certified m p A).mpr hp)
    exact ⟨q,hq,(reads.certified m q _).mp g⟩
  · intro h m σ
    apply (sat_replay t m.R A d σ).mpr
    intro p hp
    obtain ⟨q,hq,g⟩ := h m p ((reads.certified m p A).mp hp)
    exact ⟨q,hq,(reads.certified m q _).mpr g⟩

theorem sit (std : StandardCodes P) (cmb : Combine P) (replay : ReplayAt P t (G t)) :
    T0.Proves (SITFormula t) :=
  sit_of_laws T0 t (fun h => reads.d1 std h) (reads.d2 cmb) ((reads.d3_iff _).mpr replay)

theorem sit_of_polynomial (std : StandardCodes P) (cmb : Combine P)
    (poly : T0.Proves (UniformB.replaySentence t (G t) d)) :
    T0.Proves (imp (Con t) (neg (box t (Con t)))) :=
  reads.sit std cmb (((reads.polynomial_iff _ _).mp poly).replay)

end Exact

namespace Representation

variable (c : Representation P)
theorem agree (m : World) (σ τ : Val m.D) (hp : τ 0 = σ 3) (ha : τ 1 = σ 2) :
    m.M.sat σ c.test.check ↔ m.O.sat τ c.functional := by
  rw [c.reads m,(c.correct m).2 τ,hp,ha]

/-- Every representation on zero-level worlds restricts to a representation
on the earlier, stronger model class. Neither formula is changed. -/
def restrict : FragU.Representation (fun m => P (World.fromPositive m)) :=
  ⟨c.test,c.functional,fun m => c.reads (World.fromPositive m),c.bounded,
    fun m => c.correct (World.fromPositive m)⟩

theorem positive_comparison (h : ∀ (m : FragTable.Model) p a,
    P (World.fromPositive m) p a ↔ FragU.Checker.check FragLengthGraph.lengthF 0 m p a)
    (m : FragTable.Model) (σ : Val m.D) :
    m.M.sat σ c.test.check ↔ m.M.sat σ (FragPositive.checker 0).check :=
  (c.restrict.reads m σ).trans ((h m _ _).trans
    ((FragU.ordinary FragLengthGraph.lengthF 0).reads m σ).symm)

end Representation
end
end SIT.Sharp
