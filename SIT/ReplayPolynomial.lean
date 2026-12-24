import SIT.WordReplay
import SIT.UniformPolynomial

/-!
# From local replay templates to a polynomially bounded ordinary proof

The final block is a fixed H derivation. All other length calculations
are in the given model. The last corollaries indicate exactly which
local hypotheses remain to obtain the internal replay sentence.
-/

namespace SIT.WordReplay
open Semantics RingOps Scan UniformB Words
open Param (Model Ctx WFun Fun Family)
open Arithmetic (base)
variable {m : Model} {L : Family} {C D : Nat} {A E B : Fm} {p s q : m.R.Word}

def factor (p : m.R.Word) := m.R.addFn p.code (m.R.emb 2)

theorem scale_factor (p : m.R.Word) : m.M.le p.scale (factor p) :=
  m.R.trans p.scale_le_code (m.R.le_add_right _ _)

theorem two_factor (p : m.R.Word) : m.M.le (m.R.emb 2) (factor p) :=
  m.R.le_add_left _ _

theorem fixed_cost (p : m.R.Word) (ts : List Tok) :
    m.M.le (m.R.word ts).scale (power m (factor p) (4*ts.length)) := by
  have h := power_mono (two_factor p) (4*ts.length)
  rw [power_emb,Nat.pow_mul] at h
  exact h

theorem code_bound (h : m.M.le q.scale (power m (factor p) D)) :
    m.M.le q.code (power m (factor p) (D+1)) := by
  refine m.R.trans (m.R.le_of_lt q.code_lt_twice) ?_
  rw [← m.R.mul_two,power]
  exact m.R.mul_le_mul h (two_factor p)

/-- Context and local hypotheses supplied after the description pass.
The seed is the actual proof of its certificates. -/
structure Setup (L : Family) (C D : Nat) (A E : Fm) (m : Model) (p : m.R.Word) where
  Γ : Ctx
  src : WFun Γ
  seed : WFun Γ
  bound : Fun Γ
  liftLine : Transform Γ
  labelDef : Within Γ L bound
  lineDef : LiftDef Γ liftLine
  srcDef : WNum Γ src
  seedDef : WNum Γ seed
  boundDef : Num Γ bound
  free : 0 ∉ Γ.names
  σ : Val m.D
  x : Γ.X m
  sat : Γ.sat m σ x
  input : src m x = p
  initial : Good (L m) (seed m x)
  seedCost : m.M.le (seed m x).scale (power m (factor p) D)
  budget : m.M.le (limit (C+C) (seed m x) (src m x)) (bound m x)
  library : Templates (L m) (liftLine m x) C (src m x) (seed m x)
  finalLine : liftLine m x (m.R.word (word A)) = m.R.word (word E)

theorem Setup.replay (z : Setup L C D A E m p)
    (source : (m.R.stream m.ind).accept (L m) p (m.R.word (word A))) :
    ∃ u, Good (L m) u ∧ (m.R.stream m.ind).member u (m.R.word (word E)) ∧
      m.M.le u.scale (power m (factor p) (D+(C+C))) := by
  have hi := z.input
  rw [← hi] at source
  obtain ⟨u,hg,hm,hu⟩ := terminal z.labelDef z.lineDef z.srcDef z.seedDef z.boundDef
    z.free z.sat z.library source z.initial z.budget
  rw [z.finalLine] at hm
  rw [hi] at hu
  refine ⟨u,hg,hm,m.R.trans hu ?_⟩
  rw [Scan.power_add]
  exact m.R.mul_le_mul z.seedCost (power_mono (scale_factor p) _)

/-- The only standard proof word in this estimate is the fixed
terminal implication. The output consists of the certificate proof,
the replay, that implication's proof, and the literal last MP. -/
theorem Setup.close (z : Setup L C D A E m p)
    (anchor : m.R.Anchors (L m))
    (source : (m.R.stream m.ind).accept (L m) p (m.R.word (word A)))
    {w : List Fm} (tail : Replay.Derivation (H base Empty) [] (w ++ [Form.imp E B])) :
    ∃ q : m.R.Word, m.M.le q.code (power m (factor p)
      (D+(C+C) + 4*(proofWord ((w ++ [Form.imp E B]) ++ [B])).length + 1)) ∧
        (m.R.stream m.ind).accept (L m) q (m.R.word (word B)) := by
  let lines := w ++ [Form.imp E B]
  have hw : (m.R.stream m.ind).accept (L m) (m.R.word (proofWord lines))
      (arrow (L m) (m.R.word (word E)) (m.R.word (word B))) := by
    unfold arrow join
    rw [← m.R.word_imp m.ind anchor]
    exact ⟨m.R.good_of_derivation m.ind anchor tail,m.R.word_clean m.ind _,
      _,m.R.proof_break m.ind w,m.R.word_snoc m.ind _ _⟩
  obtain ⟨u,hg,hm,hu⟩ := z.replay source
  have form := (anchor.form (m.R.word_code (word B))).mpr ⟨B,rfl⟩
  obtain ⟨hacc,he⟩ := finish hg hm hw form (m.R.word_clean m.ind _)
  refine ⟨_,code_bound ?_,hacc⟩
  rw [he,Scan.power_add]
  apply m.R.mul_le_mul hu
  have ht := fixed_cost p (proofWord (lines ++ [B]))
  rw [m.R.word_snoc m.ind] at ht
  rw [← push_scale]
  exact ht

open Graph Fixed

def Prepared (L : Family) (C D : Nat) (A E : Fm) :=
  ∀ (m : Model) (p : m.R.Word), (m.R.stream m.ind).accept (L m) p (m.R.word (word A)) →
    Nonempty (Setup L C D A E m p)

variable {t : Graph.Test}

theorem bounded (anchor : ∀ m : Model, m.R.Anchors (L m))
    (plan : Prepared L C D A E)
    (tail : Provable base (Form.imp E ((withChecker t).box A))) :
    ∃ d, BoundedReplay t L A d := by
  obtain ⟨w,hw⟩ := tail
  let B := (withChecker t).box A
  refine ⟨D+(C+C) + 4*(proofWord ((w ++ [Form.imp E B]) ++ [B])).length + 1,?_⟩
  intro m p hp
  obtain ⟨z⟩ := plan m p hp
  exact z.close (anchor m) hp hw

theorem sentence (reads : Reads t L) (anchor : ∀ m : Model, m.R.Anchors (L m))
    (plan : Prepared L C D A E)
    (tail : Provable base (Form.imp E ((withChecker t).box A))) :
    ∃ d, Provable base (replaySentence t A d) := by
  obtain ⟨d,h⟩ := bounded anchor plan tail
  exact ⟨d,(reads.bounded_iff A d).mpr h⟩

theorem sit (reads : Reads t L) (anchor : ∀ m : Model, m.R.Anchors (L m))
    (plan : Prepared L C D (withChecker t).G E)
    (tail : Provable base (Form.imp E ((withChecker t).box (withChecker t).G))) :
    Provable base (Form.imp (withChecker t).Con
      (Form.neg ((withChecker t).box (withChecker t).Con))) := by
  obtain ⟨_,h⟩ := bounded anchor plan tail
  exact reads.sit_of_replay anchor h.replay

end SIT.WordReplay
