import SIT.FragCalcCanonical
import SIT.FragModalCore
import SIT.FragModalAnchors

/-!
# Derivability in a fragment of the ordinary Hilbert calculus

The finite base alone suffices for the numerical fixed point. Given a test
reading the actual stream checker on every input in the fragment models,
standard label agreement gives D1 and the stream concatenation laws give
D2. For this same test the remaining D3 obligation is equivalent to replay
on arbitrary internal words. The stronger version includes the original
polynomial bound and its exact relational sentence.
-/
namespace SIT.FragModal
open Semantics Words Form Fixed Graph

variable {T : Theory} {t : Test} {A : Fm}

theorem proves_iff (T : Theory) (hw : A.WF) :
    T.Proves A ↔ ∀ m : Model T, m.M.Valid A := by
  refine ⟨fun h m => FragCalc.sound m.hb m.hi h, ?_⟩
  intro h
  apply FragCalc.complete T.wf hw
  intro D nd M hb hi
  exact h (Model.ofModels M hb hi)

/-- Numeric representation by the project’s concrete header certificate. -/
theorem diagonal (T : Theory) (t : Test) (n : Nat) :
    T.Proves (imp (Numeral.num 4 n)
      (iff (withChecker t).graph (Numeral.num 2 ((withChecker t).diag.applyCode n)))) := by
  refine (proves_iff T ?_).mpr ?_
  · exact ⟨Numeral.wf _ _,(withChecker t).graphWF,Numeral.wf _ _⟩
  intro m σ
  rw [Str.sat,m.R.toStandard.num_iff,Str.sat,m.R.toStandard.num_iff]
  exact sat_diag m.R.toStandard t n σ

theorem fixed_point (T : Theory) (t : Test) :
    T.Proves (iff (withChecker t).G (imp ((withChecker t).box (withChecker t).G) bot)) := by
  have wf := (withChecker t).wellFormed
  refine (proves_iff T ?_).mpr ?_
  · exact ⟨wf.fixed.1,(wf.box _).1,trivial⟩
  exact fun m σ => sat_fixed_iff m.R.toStandard t σ

theorem basis (T : Theory) : Modal.Basis T.Proves imp :=
  ⟨fun _ _ => .ax (.k _ _), fun _ _ _ => .ax (.s _ _ _), fun ha hab => hab.mp ha⟩

theorem sit_of_laws (T : Theory) (t : Test)
    (d1 : ∀ {A : Fm}, T.Proves A → T.Proves ((withChecker t).box A))
    (d2 : ∀ A B : Fm, T.Proves (imp ((withChecker t).box (imp A B))
        (imp ((withChecker t).box A) ((withChecker t).box B))))
    (d3 : T.Proves (imp ((withChecker t).box (withChecker t).G)
        ((withChecker t).box ((withChecker t).box (withChecker t).G)))) :
    T.Proves (imp (withChecker t).Con (neg ((withChecker t).box (withChecker t).Con))) := by
  let s := withChecker t
  have fixed := fixed_point T t
  have fwd : T.Proves (imp s.G (imp (s.box s.G) bot)) :=
    (FragCalc.Provable.ax (.iL _ _)).mp fixed
  have rev : T.Proves (imp (imp (s.box s.G) bot) s.G) :=
    (FragCalc.Provable.ax (.iR _ _)).mp fixed
  have h := Modal.sit (basis T) bot s.box s.G d1 d2 fwd rev d3
  have c : T.Proves (imp s.Con (imp (s.box bot) bot)) := .absurd _ _
  exact (FragCalc.Provable.cp _ _).mp ((basis T).chain ((d2 _ _).mp (d1 c)) h)

abbrev Family (T : Theory) := (m : Model T) → Lines.Labels m.R.Word

/-- Exactly the stream algebra needed to print fixed proof patterns. -/
def Theory.HasWords (T : Theory) : Prop := ∀ m : Model T, FragWord.Laws m.M

theorem Theory.Positive.hasWords (h : T.Positive) : T.HasWords := fun m => (m.weak h).laws

instance : Coe T.Positive T.HasWords := ⟨Theory.Positive.hasWords⟩

theorem Model.laws (m : Model T) (h : T.HasWords) : FragWord.Laws m.M := h m

abbrev Model.stream (m : Model T) (h : T.Positive) := FragWord.stream m.R (m.weak h)

abbrev Model.wordStream (m : Model T) (h : T.HasWords) := FragWord.stream m.R (m.laws h)

def Accept (h : T.Positive) (L : Family T) (m : Model T) (p : m.R.Word) (A : Fm) :=
  (m.stream h).accept (L m) p (m.R.word (word A))

/-- Uniform interpretation on all assignments, also those with invalid codes. -/
def Reads (h : T.Positive) (t : Test) (L : Family T) :=
  ∀ (m : Model T) (σ : Val m.D), m.M.sat σ t.check ↔
    ∃ p a : m.R.Word, p.code = σ 3 ∧ a.code = σ 2 ∧ (m.stream h).accept (L m) p a

def Agrees (L : Family T) := ∀ m : Model T, Anchors m.R T (L m)

def ReplayAt (h : T.Positive) (t : Test) (L : Family T) (A : Fm) :=
  ∀ (m : Model T) (p : m.R.Word), Accept h L m p A →
    ∃ q, Accept h L m q ((withChecker t).box A)

def PolynomialAt (h : T.Positive) (t : Test) (L : Family T) (A : Fm) (d : Nat) :=
  ∀ (m : Model T) (p : m.R.Word), Accept h L m p A →
    ∃ q : m.R.Word, m.M.le q.code (power m.R (m.R.addFn p.code (m.R.emb 2)) d) ∧
      Accept h L m q ((withChecker t).box A)

namespace Reads
variable {h : T.Positive} {L : Family T} (reads : Reads h t L)

include reads

theorem test_iff (m : Model T) (p a : m.D) :
    TestAt t m.M p a ↔ ∃ x y : m.R.Word, x.code = p ∧ y.code = a ∧
      (m.stream h).accept (L m) x y := by
  let σ : Val m.D := fun i => if i = 3 then p else a
  exact (sat_test t m.M σ).symm.trans (reads m σ)

theorem certified_iff (m : Model T) (p : m.D) (A : Fm) :
    Certified m.R.toStandard t p A ↔ ∃ x : m.R.Word, x.code = p ∧ Accept h L m x A := by
  rw [Certified,reads.test_iff]
  constructor
  · rintro ⟨x,y,hx,hy,hp⟩
    have eq := FragWord.Word.code_inj (m.weak h) (hy.trans (m.R.word_code _).symm)
    rw [eq] at hp
    exact ⟨x,hx,hp⟩
  · rintro ⟨x,hx,hp⟩
    exact ⟨x,_,hx,m.R.word_code _,hp⟩

theorem box_iff (m : Model T) (σ : Val m.D) (A : Fm) :
    m.M.sat σ ((withChecker t).box A) ↔ ∃ p, Accept h L m p A := by
  rw [sat_box m.R.toStandard]
  simp only [HasProof,reads.certified_iff]
  exact ⟨fun ⟨_,p,_,ha⟩ => ⟨p,ha⟩, fun ⟨p,ha⟩ => ⟨_,p,rfl,ha⟩⟩

theorem standard (anchors : Agrees L) (m : Model T) (p a : Nat) :
    TestAt t m.M (m.R.emb p) (m.R.emb a) ↔
      FragCheck.checkCode T.allowed T.axioms p a = true := by
  rw [reads.test_iff m,FragCheck.checkCode_iff]
  exact accept_iff m.R (m.weak h) (anchors m) p a

theorem d1 (anchors : Agrees L) (ha : T.Proves A) :
    T.Proves ((withChecker t).box A) := by
  obtain ⟨p,hp⟩ := FragCheck.provable_iff_code.mp ha
  apply (proves_iff T ((withChecker t).wellFormed.box A).1).mpr
  intro m σ
  exact (sat_box m.R.toStandard t A σ).mpr ⟨m.R.emb p,(reads.standard anchors m p _).mpr hp⟩

theorem d2 (anchors : Agrees L) (A B : Fm) :
    T.Proves (imp ((withChecker t).box (imp A B))
      (imp ((withChecker t).box A) ((withChecker t).box B))) := by
  have wf := (withChecker t).wellFormed
  refine (proves_iff T ?_).mpr ?_
  · exact ⟨(wf.box _).1,(wf.box _).1,(wf.box _).1⟩
  intro m σ
  rw [Str.sat, Str.sat, reads.box_iff, reads.box_iff, reads.box_iff]
  rintro ⟨p,hp⟩ ⟨q,hq⟩
  unfold Accept at *
  rw [word_imp m.R (m.weak h) (anchors m)] at hp
  exact ⟨_,(m.stream h).accept_mp _ hp hq
    ((anchors m).form (m.R.word_code _ ) |>.mpr ⟨B,rfl⟩) (FragWord.word_clean m.R (m.weak h) B)⟩

theorem d3_iff (A : Fm) :
    T.Proves (imp ((withChecker t).box A) ((withChecker t).box ((withChecker t).box A))) ↔
      ReplayAt h t L A := by
  have wf := (withChecker t).wellFormed
  rw [proves_iff T (A := imp ((withChecker t).box A) ((withChecker t).box ((withChecker t).box A))) ⟨(wf.box _).1,(wf.box _).1⟩]
  constructor
  · intro hvalid m p hp
    have r := hvalid m (fun _ => m.R.emb 0)
    rw [Str.sat,reads.box_iff,reads.box_iff] at r
    exact r ⟨p,hp⟩
  · intro r m σ
    rw [Str.sat,reads.box_iff,reads.box_iff]
    exact fun ⟨p,hp⟩ => r m p hp

theorem polynomial_iff (A : Fm) (d : Nat) :
    T.Proves (UniformB.replaySentence t A d) ↔ PolynomialAt h t L A d := by
  rw [proves_iff T (UniformB.replaySentence_wf t A d)]
  constructor
  · intro valid m p hp
    have r := (sat_replay t m.R A d _).mp (valid m (fun _ => m.R.emb 0))
    obtain ⟨q,hq,hc⟩ := r p.code ((reads.certified_iff m _ A).mpr ⟨p,rfl,hp⟩)
    obtain ⟨w,rfl,hw⟩ := (reads.certified_iff m q _).mp hc
    exact ⟨w,hq,hw⟩
  · intro r m σ
    apply (sat_replay t m.R A d σ).mpr
    intro p hp
    obtain ⟨w,rfl,hw⟩ := (reads.certified_iff m p A).mp hp
    obtain ⟨q,hq,hc⟩ := r m w hw
    exact ⟨q.code,hq,(reads.certified_iff m _ _).mpr ⟨q,rfl,hc⟩⟩

theorem sit (anchors : Agrees L) (replay : ReplayAt h t L (withChecker t).G) :
    T.Proves (imp (withChecker t).Con (neg ((withChecker t).box (withChecker t).Con))) :=
  sit_of_laws T t (fun ha => reads.d1 anchors ha) (reads.d2 anchors)
    ((reads.d3_iff _).mpr replay)

theorem checked (anchors : Agrees L) (replay : ReplayAt h t L (withChecker t).G) :
    ∃ p, FragCheck.checkCode T.allowed T.axioms p
      (code (imp (withChecker t).Con (neg ((withChecker t).box (withChecker t).Con)))) = true :=
  FragCheck.provable_iff_code.mp (reads.sit anchors replay)

end Reads

theorem PolynomialAt.replay {h : T.Positive} {L : Family T} {d : Nat}
    (r : PolynomialAt h t L A d) : ReplayAt h t L A :=
  fun m p hp => let ⟨q,_,hq⟩ := r m p hp; ⟨q,hq⟩

end SIT.FragModal
