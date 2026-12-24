import SIT.UniformInput
import SIT.Anchors

/-!
# A checker formula with its full model interpretation

The supplied classifiers operate on actual words. The checker test
obtained here agrees with the entire semantic stream relation in every
model and has a bounded equivalent using only fixed numerals and the
specified polynomial parameter. The standard anchors enter only in the
separate corollaries on literal checking and distribution.
-/

namespace SIT.UniformB
open Semantics Words Graph
open Param (Model Family)

def Checks (L : Family) (m : Model) (p a : m.D) : Prop :=
  ∃ w b : m.R.Word, w.code = p ∧ b.code = a ∧
    (m.R.stream m.ind).accept (L m) w b

def Reads (t : Test) (L : Family) : Prop :=
  ∀ m (σ : Val m.D), m.M.sat σ t.check ↔ Checks L m (σ 3) (σ 2)

def IsBounded (t : Test) (T : Limit) : Prop :=
  ∃ a : Fm, a.bounded = true ∧ 1 ∉ a.vars ∧
    (∀ i, i ∉ (capped T).names → a.Fresh i) ∧
    ∀ (m : Model) (σ : Val m.D), (capped T).sat m σ (σ 2,σ 3) →
      (m.M.sat σ t.check ↔ m.M.sat σ a)

variable {t : Test} {L : Family} {T : Limit}

theorem Within.test (h : Within (capped T) L (fun _ x => x.2)) (ht : ComputableLimit T) :
    ∃ t : Test, Reads t L ∧ IsBounded t T := by
  have hp : Pred (capped T) (fun m x => Checks L m x.2 x.1) :=
    h.acceptCodes (capped.second T) (capped.first T)
  obtain ⟨a,w,v,s⟩ := hp.eliminate ht
  have f : ∀ i, i ≠ 2 → i ≠ 3 → a.Fresh i := by
    intro i hi hj
    apply v
    change i ∉ [2,3]
    simp [hi,hj]
  have r : Reads ⟨a,w,f⟩ L := fun m σ => s _ _ (σ 2,σ 3) ⟨rfl,rfl,by simp⟩
  obtain ⟨b,hb,h1,u,j⟩ := hp
  exact ⟨_,r,b,hb,h1,u,fun m σ hs => (r m σ).trans (j m σ (σ 2,σ 3) hs).symm⟩

theorem extract (s : ∀ m, ModelSchema.Syntax m)
    (h : ModelSchema.Bounded (capped scanLimit) (fun m x => (s m).cap x.2)) :
    ∃ t : Test, Reads t (fun m => (s m).labels) ∧ IsBounded t scanLimit :=
  (h.within (capped.second _) (capped.impTag _) (capped.allTag _)).test scanLimit_computable

theorem Reads.accurate (h : Reads t L) (anchor : ∀ m : Model, m.R.Anchors (L m)) :
    Param.Accurate t := by
  intro m σ p a ha hp
  rw [h,ha,hp]
  exact m.R.accept_iff m.ind (anchor m) p a

/-- Provability of an arbitrary model word, without an assumption that
    the formula or its proof has standard length. -/
def Proves (L : Family) (m : Model) (a : m.R.Word) : Prop :=
  ∃ p, (m.R.stream m.ind).accept (L m) p a

theorem Reads.proves (h : Reads t L) (m : Model) (a : m.R.Word) :
    (∃ σ : Val m.D, σ 2 = a.code ∧ m.M.sat σ t.check) ↔ Proves L m a := by
  constructor
  · rintro ⟨σ,he,hs⟩
    obtain ⟨w,b,_,hb,hw⟩ := (h m σ).mp hs
    exact ⟨w,RingOps.Word.code_inj m.ind (hb.trans he) ▸ hw⟩
  · rintro ⟨w,hw⟩
    let σ := set (fun _ => a.code) 3 w.code
    exact ⟨σ,rfl,(h m σ).mpr ⟨w,a,rfl,rfl,hw⟩⟩

theorem Reads.box (h : Reads t L) (m : Model) (A : Fm) (σ : Val m.D) :
    m.M.sat σ ((Fixed.withChecker t).box A) ↔ Proves L m (m.R.word (word A)) := by
  rw [Param.sat_box_iff,← h.proves,m.R.word_code]
  rfl

section
variable {m : Model} {a b v : m.R.Word}

theorem Proves.form (ha : Proves L m a) : (L m).form a := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨r,hr⟩ := (m.R.stream m.ind).accept_member (L m) hp
  exact (hp.1.2 r a hr).1

theorem Proves.clean (ha : Proves L m a) : (m.R.stream m.ind).clean a := by
  obtain ⟨_,hp⟩ := ha
  exact hp.2.1

theorem Proves.of_ax (hf : (L m).form a) (hc : (m.R.stream m.ind).clean a)
    (hx : (L m).ax a) : Proves L m a :=
  ⟨_,(m.R.stream m.ind).accept_ax (L m) hf hc hx⟩

theorem Proves.gen (ha : Proves L m a) (hv : (L m).name v)
    (hf : (L m).form b) (hc : (m.R.stream m.ind).clean b)
    (he : b = (m.R.stream m.ind).cat (L m).allTag ((m.R.stream m.ind).cat v a)) :
    Proves L m b := by
  obtain ⟨_,hp⟩ := ha
  exact ⟨_,(m.R.stream m.ind).accept_gen (L m) hp hv hf hc he⟩

theorem Proves.mp (hi : Proves L m
    ((m.R.stream m.ind).cat (L m).impTag ((m.R.stream m.ind).cat a b)))
    (ha : Proves L m a) (hf : (L m).form b) : Proves L m b := by
  obtain ⟨_,hp⟩ := hi
  obtain ⟨_,hq⟩ := ha
  refine ⟨_,(m.R.stream m.ind).accept_mp (L m) hp hq hf ?_⟩
  let S := m.R.stream m.ind
  rintro ⟨u,v,he⟩
  refine hp.2.1 ⟨S.cat (L m).impTag (S.cat a u),v,?_⟩
  change S.cat _ (S.cat _ b) = S.cat (S.cat _ S.sep) v
  rw [he]
  repeat rw [S.assoc]

end

theorem Reads.closed (h : Reads t L) (anchor : ∀ m : Model, m.R.Anchors (L m)) :
    Param.Closed t := by
  intro m A B σ τ hs ht hσ hτ
  have hi := (h.proves m (m.R.word (word (A.imp B)))).mp
    ⟨σ,hs.trans (m.R.word_code _).symm,hσ⟩
  have ha := (h.proves m (m.R.word (word A))).mp
    ⟨τ,ht.trans (m.R.word_code _).symm,hτ⟩
  rw [m.R.word_imp m.ind (anchor m)] at hi
  have hf := ((anchor m).form (m.R.word_code (word B))).mpr ⟨B,rfl⟩
  obtain ⟨ρ,e,hρ⟩ := (h.proves m _).mpr (hi.mp ha hf)
  exact ⟨ρ,e.trans (m.R.word_code _),hρ⟩

theorem Reads.d1 (h : Reads t L) (anchor : ∀ m : Model, m.R.Anchors (L m)) {A : Fm}
    (ha : Provable Arithmetic.base A) :
    Provable Arithmetic.base ((Fixed.withChecker t).box A) :=
  (Fixed.withChecker t).d1 (h.accurate anchor).reflects ha

theorem Reads.d2 (h : Reads t L) (anchor : ∀ m : Model, m.R.Anchors (L m)) (A B : Fm) :
    Provable Arithmetic.base (Form.imp ((Fixed.withChecker t).box (A.imp B))
      (Form.imp ((Fixed.withChecker t).box A) ((Fixed.withChecker t).box B))) :=
  (h.closed anchor).d2 A B

end SIT.UniformB
