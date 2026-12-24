import SIT.FragDefFun
import SIT.FragLengthDef

/-!
# Bits at arbitrary internal positions

A set bit at position j is witnessed by a length jump p at j and
a remainder modulo 2p in the upper half. The complement has a short
witness too. A position at or beyond the length has value zero even
when there is no jump at that index in the model.
-/

namespace SIT.FragMask
open Semantics FragBuss
variable {D : Type} {R : Ops D} {i : Nat} (h : R.Models i)
variable {j m q r p k s : D}

/-- The j-th binary digit of m (least significant first). -/
def bit (m j : D) : Prop :=
  ∃ p, h.lenOps.Jump j p ∧ ∃ q r,
    h.ring.addFn (h.ring.mulFn q (h.ring.mulFn (h.ring.emb 2) p)) r = m ∧
      h.ring.LT r (h.ring.mulFn (h.ring.emb 2) p) ∧ R.le p r

theorem bit_iff (hp : h.lenOps.Jump j p)
    (he : h.ring.addFn (h.ring.mulFn q (h.ring.mulFn (h.ring.emb 2) p)) r = m)
    (hr : h.ring.LT r (h.ring.mulFn (h.ring.emb 2) p)) :
    bit h m j ↔ R.le p r := by
  refine ⟨?_,fun l => ⟨_,hp,q,r,he,hr,l⟩⟩
  rintro ⟨u,hu,a,b,ea,hb,l⟩
  obtain rfl := hu.unique hp
  rwa [(h.ring.division_unique (he.trans ea.symm) hr hb).2]

theorem bit_length (b : bit h m j) : h.ring.LT j (R.len m) := by
  obtain ⟨p,hp,q,r,rfl,_,l⟩ := b
  exact (hp.le_iff _).mp (h.ring.trans l (h.ring.le_add_left _ _))

theorem bit_small (hp : h.lenOps.Jump j p)
    (hm : h.ring.LT m (h.ring.mulFn (h.ring.emb 2) p)) :
    bit h m j ↔ R.le p m := by
  refine bit_iff h hp (q := h.ring.emb 0) ?_ hm
  rw [h.ring.zero_mul,h.ring.zero_add]

theorem bit_new (hp : h.lenOps.Jump j p) (hm : h.ring.LT m p) :
    bit h (h.ring.addFn m p) j := by
  apply (bit_small h hp ?_).mpr (h.ring.le_add_left _ _)
  rw [h.ring.two_mul,h.ring.add_lt]
  exact hm

theorem bit_low (hm : R.le (R.len m) j) : ¬ bit h m j :=
  fun b => bit_length h b hm

variable (hi : 1 ≤ i)
include hi

theorem bit_keep (hp : h.lenOps.Jump j p) (lk : h.ring.LT k j) (m : D) :
    bit h (h.ring.addFn m p) k ↔ bit h m k := by
  have hl : R.le k (R.len p) :=
    h.ring.trans (h.ring.le_of_lt lk) (by rw [← h.len_eq, hp.2]; exact h.ring.le_add_right _ _)
  obtain ⟨s,_,hs,_⟩ := h.bit_power hl
  have ls := (hs.double.index_le hp).mpr ((h.ring.lt_iff _ _).mp lk)
  obtain ⟨u,eu⟩ := FragScale.pow_dvd h.ring
    ((h.ind.weak hi) _ FragScale.shape FragScale.fresh)
    (h.jump_pow hi hs.double) (h.jump_pow hi hp) ls
  obtain ⟨q,r,e,l⟩ := FragWord.division h.ring (h.ind.weak hi) m _ hs.double.ne_zero
  rw [bit_iff h hs e l]
  apply bit_iff h hs (q := h.ring.addFn q u) _ l
  rw [h.ring.add_mul,h.ring.mul_comm u,eu,h.ring.add_assoc,
    h.ring.add_comm p,← h.ring.add_assoc,e]

/-- The same bounded division computation serves both signs of a digit. -/
def Read (m j : D) (F : D → D → Prop) : Prop :=
  ∃ p, R.le p (R.succ (R.add m m)) ∧ h.lenOps.Jump j p ∧
    ∃ q, R.le q m ∧ ∃ r, R.le r m ∧
      h.ring.addFn (h.ring.mulFn q (h.ring.mulFn (h.ring.emb 2) p)) r = m ∧
        h.ring.LT r (h.ring.mulFn (h.ring.emb 2) p) ∧ F p r

private theorem read_at (l : h.ring.LT j (R.len m)) (F : Prop → Prop) :
    Read h m j (fun p r => F (R.le p r)) ↔ F (bit h m j) := by
  constructor
  · rintro ⟨p,_,hp,q,_,r,_,e,b,g⟩
    rwa [bit_iff h hp e b]
  · intro g
    obtain ⟨p,lp,hp,_⟩ := h.bit_power (h.ring.le_of_lt l)
    obtain ⟨q,lq,r,lr,_,_,b,e,a⟩ :=
      FragWord.division_bounded h.ring (h.ind.weak hi) m _ hp.double.ne_zero
    rw [← e] at a
    exact ⟨_,lp,hp,_,lq,_,lr,a,b,(congrArg F (propext (bit_iff h hp a b))).mp g⟩

theorem bit_yes (m j : D) : Read h m j R.le ↔ bit h m j := by
  constructor
  · rintro ⟨p,_,hp,q,_,r,_,e,b,g⟩
    exact ⟨p,hp,q,r,e,b,g⟩
  · intro b
    exact (read_at h hi (bit_length h b) id).mpr b

theorem bit_no (m j : D) :
    (R.le (R.len m) j ∨ Read h m j (fun p r => ¬ R.le p r)) ↔ ¬ bit h m j := by
  constructor
  · rintro (l|⟨p,_,hp,q,_,r,_,e,b,g⟩)
    · exact bit_low h l
    · rwa [bit_iff h hp e b]
  · intro n
    by_cases l : R.le (R.len m) j
    · exact Or.inl l
    · exact Or.inr ((read_at h hi l Not).mpr n)

end SIT.FragMask

namespace SIT.FragDef
open FragBuss FragMask
variable {D : Type} {R : Ops D} {i : Nat} {Γ : Ctx D} {m j : Fn Γ}

theorem Num.readBit (hm : Num R Γ m) (hj : Num R Γ j) (h : R.Models i)
    {F : D → D → Prop}
    (hf : ∀ {Δ : Ctx D} {p r : Fn Δ}, Num R Δ p → Num R Δ r →
      Both R Δ (fun x => F (p x) (r x))) :
    Sig R Γ (fun x => Read h (m x) (j x) F) := by
  unfold Read
  apply (hm.add hm).succ.bind
  intro Δ r e p hp
  apply ((hj.lift e).jump hp h).yes.and
  apply (hm.lift e).bind
  intro Θ s f q hq
  apply (hm.lift (e.comp f)).bind
  intro Λ t g u hu
  have hP := hp.lift (f.comp g)
  have hd := (Num.emb h Λ 2).rmul h hP
  have he := (((hq.lift g).rmul h hd).radd h hu).eq (hm.lift ((e.comp f).comp g))
  exact (he.and ((hu.lt h hd).and (hf hP hu))).yes

theorem Num.bit (hm : Num R Γ m) (hj : Num R Γ j) (h : R.Models i) (hi : 1 ≤ i) :
    Both R Γ (fun x => FragMask.bit h (m x) (j x)) := by
  constructor
  · exact (hm.readBit hj h (F := R.le) (fun hp hr => hp.le hr)).congr
      (fun _ => bit_yes h hi _ _)
  · exact ((hm.len.le hj).yes.or
      (hm.readBit hj h (F := fun p r => ¬ R.le p r) (fun hp hr => (hp.le hr).neg))).congr
      (fun _ => bit_no h hi _ _)

end SIT.FragDef
