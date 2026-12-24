import SIT.UniformReplay
import SIT.Polynomial

/-!
# The internal bounded replay sentence

These exact interpretation lemmas apply to arbitrary proof codes. The
polynomial graph is the one already used for the relational presentation.
Only its standard exponent is handled by Lean induction.
-/

namespace SIT.Polynomial
open Semantics Form
open Param (Model)

variable (m : Model)

theorem factor_model (σ : Val m.D) :
    m.M.sat σ factor ↔ σ 1 = m.R.addFn (σ 3) (m.R.emb 2) := by
  simp [factor, plusOne, Str.sat_ex, Str.sat_conj, Form.eq, Str.sat, Str.atomic,
    Semantics.set, m.R.succ_iff, m.R.add_assoc,m.R.add_emb,eq_comm]

theorem product_model (σ : Val m.D) :
    m.M.sat σ product ↔ σ 2 = m.R.mulFn (σ 0) (m.R.addFn (σ 3) (m.R.emb 2)) := by
  simp [product, factor_model, Str.sat_ex, Str.sat_conj, Str.sat, Str.atomic,
    Semantics.set,m.R.mul_iff,eq_comm]

theorem power_model (d : Nat) (σ : Val m.D) :
    m.M.sat σ (power d) ↔ σ 0 = Scan.power m (m.R.addFn (σ 3) (m.R.emb 2)) d := by
  induction d generalizing σ with
  | zero => exact m.R.toStandard.core_iff σ 1
  | succ d ih =>
    simp [power,product_model, Str.sat_ex, Str.sat_conj, ih, Form.eq, Str.sat, Str.atomic,
      Semantics.set,Scan.power]

theorem bound_model (d : Nat) (σ : Val m.D) :
    m.M.sat σ (bound d) ↔ σ 7 = Scan.power m (m.R.addFn (σ 3) (m.R.emb 2)) d := by
  simp [bound,power_model, Str.sat_ex, Str.sat_conj, Form.eq, Str.sat, Str.atomic,Semantics.set]

end SIT.Polynomial

namespace SIT.UniformB
open Semantics Words Graph Fixed Form
open Arithmetic (base)
open Param (Model Family)

/-- The input proof code is the free variable 3. -/
def prf (t : Test) (A : Fm) : Fm := all 2 (imp (Numeral.num 2 (code A)) t.check)

def replaySentence (t : Test) (A : Fm) (d : Nat) : Fm :=
  all 3 (imp (prf t A) (ex 7 (conj (Polynomial.bound d)
    (neg (bd 3 7 (neg (prf t ((withChecker t).box A))))))))

theorem prf_wf (t : Test) (A : Fm) : (prf t A).WF := ⟨Numeral.wf _ _,t.wf⟩

theorem replaySentence_wf (t : Test) (A : Fm) (d : Nat) : (replaySentence t A d).WF :=
  ⟨prf_wf t A,Polynomial.wf d,by decide,prf_wf t _⟩

variable {t : Test} {L : Family}

theorem Reads.prf_iff (h : Reads t L) (m : Model) (A : Fm) (σ : Val m.D) :
    m.M.sat σ (prf t A) ↔ ∃ p : m.R.Word, p.code = σ 3 ∧
      (m.R.stream m.ind).accept (L m) p (m.R.word (word A)) := by
  simp only [prf,Str.sat,m.R.toStandard.num_iff,set_self,h m,set_other (by decide : 3 ≠ 2)]
  constructor
  · intro hs
    obtain ⟨w,b,hw,hb,hp⟩ := hs _ rfl
    exact ⟨w,hw,RingOps.Word.code_inj m.ind (hb.trans (m.R.word_code _).symm) ▸ hp⟩
  · rintro ⟨w,hw,hp⟩ _ rfl
    exact ⟨w,_,hw,m.R.word_code _,hp⟩

theorem Reads.sat_replay (h : Reads t L) (m : Model) (σ : Val m.D) (A : Fm) (d : Nat) :
    m.M.sat σ (replaySentence t A d) ↔
      ∀ p : m.R.Word, (m.R.stream m.ind).accept (L m) p (m.R.word (word A)) →
        ∃ q : m.R.Word, m.M.le q.code (Scan.power m (m.R.addFn p.code (m.R.emb 2)) d) ∧
          (m.R.stream m.ind).accept (L m) q (m.R.word (word ((withChecker t).box A))) := by
  simp only [replaySentence,Str.sat,Str.sat_ex,Str.sat_conj,h.prf_iff,Polynomial.bound_model,
    set_self,set_other (by decide : 3 ≠ 7),set_other (by decide : 7 ≠ 3),
    Classical.not_forall,Classical.not_imp,Classical.not_not]
  constructor
  · intro r p hp
    obtain ⟨_,rfl,_,hq,q,rfl,h⟩ := r p.code ⟨p,rfl,hp⟩
    exact ⟨q,hq,h⟩
  · rintro r _ ⟨p,rfl,hp⟩
    obtain ⟨q,hq,h⟩ := r p hp
    exact ⟨_,rfl,_,hq,q,rfl,h⟩

/-- The exact stronger internal goal, with no standardness restriction
    on the input formula's proof. -/
theorem Reads.bounded_iff (h : Reads t L) (A : Fm) (d : Nat) :
    Provable base (replaySentence t A d) ↔ BoundedReplay t L A d := by
  constructor
  · intro hr m
    let σ := fun _ : Nat => m.R.emb 0
    exact (h.sat_replay m σ A d).mp (Str.sound m.R.models m.ind hr σ)
  · intro r
    refine Canon.complete (replaySentence_wf _ _ _) ?_
    intro D nd M hb hi σ
    let m : Model := ⟨D,M,ringOps hb,hi⟩
    exact (h.sat_replay m σ A d).mpr (r m)

end SIT.UniformB
