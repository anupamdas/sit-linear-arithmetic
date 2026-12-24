import SIT.SharpOneHot
import SIT.FragLengthGraph

/-!
# Reading the original relational length certificates

Both the mark test and an entire field of the old certificate can be
read using MSP bits. The field comparison quantifies only over indices.
No quantification over powers is needed in the induction formula.
-/
namespace SIT.Sharp
open FragBuss Semantics FragLengthGraph FragDef
variable {D : Type} {R : Ops D} (H : R.Models 0) {m t j p a : D}
include H

theorem msp_rem (hp : H.lenOps.Jump j p) (x : D) :
    ∃ r, H.ring.addFn (H.ring.mulFn (R.msp x j) p) r = x ∧ H.ring.LT r p := by
  obtain ⟨lo,hi⟩ := msp_div H hp x
  rw [← H.mul_eq] at lo
  obtain ⟨r,e⟩ := (H.ring.le_iff ..).mp lo
  refine ⟨r,e,?_⟩
  apply (H.ring.add_lt_left _ _ (H.ring.mulFn (R.msp x j) p)).mp
  rw [e]
  have eq : H.ring.mulFn (H.ring.addFn (R.msp x j) (H.ring.emb 1)) p =
      H.ring.addFn (H.ring.mulFn (R.msp x j) p) p := by rw [H.ring.add_mul,H.ring.one_mul]
  rw [← eq,H.mul_eq,H.add_eq,H.emb_one]
  exact hi

theorem msp_by_rem (hp : H.lenOps.Jump j p) {q r : D}
    (e : H.ring.addFn (H.ring.mulFn q p) r = m) (hr : H.ring.LT r p) :
    R.msp m j = q := by
  obtain ⟨s,f,hs⟩ := msp_rem H hp m
  exact (H.ring.division_unique (f.trans e.symm) hs hr).1

theorem mark_bit (hp : H.lenOps.Jump j p) : Mark H m p ↔ Bit R m j := by
  obtain ⟨r,e,hr⟩ := msp_rem H hp.double m
  rw [Mark.bit_iff hp,FragMask.bit_iff H hp e hr]
  have b := bit_block H hp.double (R.msp m (H.ring.addFn j (H.ring.emb 1))) r (H.ring.lt_succ j)
  rw [← H.mul_eq,← H.add_eq,e] at b
  rw [b]
  exact ⟨fun l => bit_top H (by
    have eq := (hp.interval.mpr ⟨l,hr⟩).symm
    rw [H.add_eq,H.emb_one] at eq
    exact eq), fun bit => (hp.le_iff _).mpr (bit_lt H bit)⟩

theorem field_bits (hp : H.lenOps.Jump j p) :
    Field H t p a ↔ R.le (R.len a) j ∧
      ∀ s, ¬ R.le j s → (Bit R t (R.add j s) ↔ Bit R a s) := by
  obtain ⟨r,e,hr⟩ := msp_rem H hp t
  obtain ⟨b,f,hb⟩ := msp_rem H hp (R.msp t j)
  have u : Field H t p b := ⟨_,r,by rw [f,e],hr,hb⟩
  have read (s : D) (h : ¬ R.le j s) : Bit R t (R.add j s) ↔ Bit R b s := by
    rw [← bit_msp H,← f,H.add_eq,H.mul_eq]
    exact bit_block H hp _ b h
  constructor
  · intro v
    rw [v.unique u]
    exact ⟨(hp.boundary _).mp hb,read⟩
  · rintro ⟨le,he⟩
    have h := bit_ext H le ((hp.boundary _).mp hb) (fun s h => (he s h).symm.trans (read s h))
    exact h.symm ▸ u

theorem link_half {k q : D} (hp : H.lenOps.Jump j p) (hq : H.lenOps.Jump k q)
    (e : R.half j = k) : Link H p j q k := by
  have hsq : H.lenOps.Jump (H.ring.addFn k k) (H.ring.mulFn q q) := by
    rw [H.add_eq,H.mul_eq]
    exact jump_mul H hq hq
  rcases (H.half_iff k j).mp e.symm with u|u
  · rw [← H.add_eq] at u
    exact Or.inl ⟨hp.unique (u ▸ hsq),u.symm⟩
  · have w : H.ring.addFn (H.ring.addFn k k) (H.ring.emb 1) = j := by
      rw [H.add_eq,H.add_eq,H.emb_one]
      exact u
    exact Or.inr ⟨hp.unique (w ▸ hsq.double),w.symm⟩

theorem jump_link {q b : D} (l : Link H p a q b) (g : H.lenOps.Jump b q) :
    H.lenOps.Jump a p := by
  have h : H.lenOps.Jump (H.ring.addFn b b) (H.ring.mulFn q q) := by
    rw [H.add_eq,H.mul_eq]
    exact jump_mul H g g
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact h.double

end SIT.Sharp
