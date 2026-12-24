import SIT.UniformPolynomial

/-!
# The fixed last block of the ordinary replay

A description has its free argument at 0. Provability at this
argument uses the same two-variable checker as the target box.
When the description of the last formula is fixed, append a fixed
Hilbert derivation and a single MP at the very end of the stream.
-/

namespace SIT.UniformB
open Semantics Words Graph Fixed Form
open Arithmetic (base)
open Param (Model Family)

def provAt (t : Test) : Fm :=
  all 2 (imp (Form.eq 2 0) (ex 3 t.check))

def star (t : Test) (D : Fm) : Fm :=
  all 0 (imp D (provAt t))

theorem star_wf (t : Test) {D : Fm} (hd : D.WF) : (star t D).WF :=
  ⟨hd,trivial,t.wf⟩

def DescribesCode (D A : Fm) : Prop :=
  D.WF ∧ ∀ (m : Model) (σ : Val m.D), m.M.sat σ D ↔ σ 0 = m.R.emb (code A)

variable {t : Test} {D A : Fm} {L : Family}

theorem Reads.provAt (h : Reads t L) (m : Model) (σ : Val m.D) :
    m.M.sat σ (UniformB.provAt t) ↔ ∃ b : m.R.Word, b.code = σ 0 ∧ Proves L m b := by
  simp only [UniformB.provAt,Str.sat,Form.eq,Str.atomic,Str.sat_ex,set_self,
    set_other (by decide : 0 ≠ 2),h m,set_other (by decide : 2 ≠ 3)]
  constructor
  · intro test
    obtain ⟨_,w,b,_,hb,hw⟩ := test _ rfl
    exact ⟨b,hb,w,hw⟩
  · rintro ⟨b,hb,w,hw⟩ _ rfl
    exact ⟨w.code,w,b,rfl,hb,hw⟩

theorem Reads.star_iff (h : Reads t L) (hd : DescribesCode D A) (m : Model) (σ : Val m.D) :
    m.M.sat σ (star t D) ↔ m.M.sat σ ((withChecker t).box A) := by
  rw [h.box]
  simp only [star,Str.sat,hd.2 m,h.provAt,set_self]
  constructor
  · intro lift
    obtain ⟨b,hb,hw⟩ := lift _ rfl
    exact RingOps.Word.code_inj m.ind (hb.trans (m.R.word_code _).symm) ▸ hw
  · rintro hw _ rfl
    exact ⟨_,m.R.word_code _,hw⟩

theorem Reads.last_imp (h : Reads t L) (hd : DescribesCode D A) :
    Provable base (imp (star t D) ((withChecker t).box A)) := by
  refine Canon.complete ⟨star_wf t hd.1,((withChecker t).wellFormed.box _).1⟩ ?_
  intro D nd M hb hi σ
  exact (h.star_iff hd ⟨D,M,ringOps hb,hi⟩ σ).mp

end SIT.UniformB

