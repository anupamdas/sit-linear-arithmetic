import SIT.SharpConsequences
import SIT.FragCalcPrint

/-!
# Invariance under the choice of bounded definition

For any two tests realizing the same structural algorithm in every
zero-level world, there is a fixed proof translating each particular
box. Put that proof before the replayed proof and add one modus ponens.
This transports the polynomial witness bound as well as D3 and SIT.
-/
namespace SIT.Sharp.Ordinary
open FragModal Semantics Words Form Fixed
noncomputable section
variable {s t : Graph.Test} {A B : Fm} {d : Nat}

theorem compare_boxes (hs : Exact Syntax.proof s.check) (ht : Exact Syntax.proof t.check)
    (A : Fm) : T0.Proves (imp (box s A) (box t A)) := by
  have wf : (imp (box s A) (box t A)).WF :=
    ⟨((withChecker s).wellFormed.box A).1,((withChecker t).wellFormed.box A).1⟩
  apply (World.equivalent wf).mpr
  intro m σ
  exact fun h => (ht.boxed m σ A).mpr ((hs.boxed m σ A).mp h)

private theorem constant_le (m : World) (p : m.D) (k : Nat) :
    m.M.le (m.R.emb k) (power m.R (m.R.addFn p (m.R.emb 2)) k) := by
  refine m.R.trans ?_ (power_mono (m.R.le_add_left (m.R.emb 2) p) k)
  rw [power_emb]
  exact (m.R.le _ _).mpr (Nat.le_of_lt Nat.lt_two_pow_self)

private theorem append_fixed (h : T0.Proves (imp A B)) (d : Nat) :
    ∃ e, ∀ (m : World) (p q : m.D),
      m.O.le q (power m.R (m.R.addFn p (m.R.emb 2)) d) →
      Accept Syntax.proof m q A →
      ∃ r, m.O.le r (power m.R (m.R.addFn p (m.R.emb 2)) e) ∧ Accept Syntax.proof m r B := by
  obtain ⟨k,hk⟩ := (FragPositive.check_iff _).mp h
  refine ⟨k + d + code B + pack [.sep],?_⟩
  intro m p q le hq
  have h₁ : Accept Syntax.proof m (m.R.emb k) (imp A B) := (Syntax.standard m k _).mpr hk
  obtain ⟨x,ex,hx⟩ := (ordinary.at_formula m _ _).mp h₁
  obtain ⟨y,ey,hy⟩ := (ordinary.at_formula m _ _).mp hq
  have anchors := Matcher.agrees Syntax.exam Syntax.correct m
  rw [word_imp m.R m.ind anchors] at hx
  have z := m.stream.accept_mp _ hx hy
    ((anchors.form (m.R.word_code _) |>.mpr ⟨B,rfl⟩)) (FragWord.word_clean m.R m.ind B)
  refine ⟨_,?_,(ordinary.at_formula m _ _).mpr ⟨_,rfl,z⟩⟩
  have f (a b : m.R.Word) {u v : m.D} (ha : m.M.le a.code u) (hb : m.M.le b.code v) :
      m.M.le (m.stream.cat a b).code (m.R.mulFn u v) :=
    m.R.trans (FragWord.Word.cat_code_le m.ind a b) (m.R.mul_le_mul ha hb)
  rw [power_add,power_add,power_add]
  apply f
  · apply f
    · apply f
      · rw [ex]; exact constant_le m p k
      · rw [ey]; exact le
    · rw [m.R.word_code]; exact constant_le m p (code B)
  · change m.M.le (m.R.word [.sep]).code _
    rw [m.R.word_code]
    exact constant_le m p _

theorem transfer (hs : Exact Syntax.proof s.check) (ht : Exact Syntax.proof t.check)
    (poly : T0.Proves (UniformB.replaySentence s A d)) :
    ∃ e, T0.Proves (UniformB.replaySentence t A e) := by
  obtain ⟨e,h⟩ := append_fixed (compare_boxes hs ht A) d
  refine ⟨e,(ht.polynomial_iff A e).mpr ?_⟩
  intro m p hp
  obtain ⟨q,le,hq⟩ := (hs.polynomial_iff A d).mp poly m p hp
  exact h m p q le hq

theorem Polynomial.invariant (P : Polynomial) (ht : Exact Syntax.proof t.check) :
    (∀ A, ∃ e, T0.Proves (UniformB.replaySentence t A e)) ∧
    (∀ A, T0.Proves (imp (box t A) (box t (box t A)))) ∧
    T0.Proves (imp (Con t) (neg (box t (Con t)))) := by
  have rep (A : Fm) : ∃ e, T0.Proves (UniformB.replaySentence t A e) := by
    obtain ⟨d,h⟩ := P A
    exact transfer implementation.reads ht h
  refine ⟨rep,?_,?_⟩
  · intro A
    obtain ⟨e,h⟩ := rep A
    exact (ht.d3_iff A).mpr ((ht.polynomial_iff A e).mp h).replay
  · obtain ⟨_,h⟩ := rep (G t)
    exact ht.sit_of_polynomial Syntax.standard Syntax.combine h

end
end SIT.Sharp.Ordinary
