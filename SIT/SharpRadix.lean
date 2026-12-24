import SIT.SharpLengthBits
import SIT.SharpBudget
import SIT.SharpRec

/-!
# Radix powers in arbitrary models at rank zero

Use bit comprehension for the word with a one at every fourth bit up
to the boundary. Its value u satisfies 16u+1=p+u, which witnesses the
congruence of the length jump p to one modulo fifteen.
-/
namespace SIT.Sharp
open FragBuss Semantics FragDef
variable {D : Type} {R : Ops D} (H : R.Models 0) {j p x y i : D}
include H

theorem bit_append (hp : H.lenOps.Jump j p) (hy : H.ring.LT y p) :
    Bit R (H.ring.addFn (H.ring.mulFn x p) y) i ↔
      Bit R y i ∨ ∃ k, H.ring.addFn k j = i ∧ Bit R x k := by
  by_cases le : R.le j i
  · obtain ⟨k,e⟩ := (H.ring.le_iff ..).mp le
    rw [← e]
    have hi : R.le j (H.ring.addFn j k) := H.ring.le_add_right ..
    have ne : ¬ Bit R y (H.ring.addFn j k) := fun b =>
      bit_lt H b (H.discrete.trans ((hp.boundary _).mp hy) hi)
    have eq := msp_by_rem H hp (q := x) rfl hy
    have read : Bit R (H.ring.addFn (H.ring.mulFn x p) y) (H.ring.addFn j k) ↔ Bit R x k := by
      rw [H.add_eq j,← bit_msp H,eq]
    rw [read,or_iff_right ne]
    refine ⟨fun b => ⟨k,H.ring.add_comm ..,b⟩,?_⟩
    rintro ⟨l,f,b⟩
    rw [H.ring.add_comm j k] at f
    exact H.ring.add_cancel f ▸ b
  rw [H.add_eq,H.mul_eq,bit_block H hp x y le]
  refine ⟨Or.inl,?_⟩
  rintro (b | ⟨k,e,_⟩)
  · exact b
  · exact (le (e ▸ H.ring.le_add_left j k)).elim

theorem jump16 : H.lenOps.Jump (H.ring.emb 4) (H.ring.emb 16) :=
  Budget.standardJump H.ring H.lenOps 4

private theorem grid (hp : H.lenOps.Jump (H.ring.mulFn j (H.ring.emb 4)) p) :
    ∃ u, H.ring.LT u p ∧ ∀ i, Bit R u i ↔
      ∃ k, H.ring.LT k j ∧ H.ring.mulFn k (H.ring.emb 4) = i := by
  have limit : R.le (H.ring.mulFn j (H.ring.emb 4)) (R.len p) := by
    change R.graphs.le _ (H.lenOps.len p)
    rw [hp.2]
    exact H.ring.le_add_right ..
  let F (p i : D) := ∃ k, R.le k (R.len p) ∧ H.ring.mulFn k (H.ring.emb 4) = i
  have defF : Def2 R F := by
    intro Γ p i hp hi
    refine hp.sharpEx (F := fun x k => H.ring.mulFn k (H.ring.emb 4) = i x) ?_
    intro Δ r e k hk
    exact (Num.rmul H hk (Num.emb H Δ 4)).eqS (hi.lift e)
  obtain ⟨u,len,read⟩ := bitComp1 H (F := F) defF p limit
  refine ⟨u,(hp.boundary _).mpr len,fun i => ?_⟩
  have nz : H.ring.emb 4 ≠ H.ring.emb 0 := fun e => absurd (H.ring.inj e) (by decide)
  constructor
  · intro b
    have lt := H.ring.lt_of_lt_of_le (bit_lt H b) len
    obtain ⟨k,_,rfl⟩ := (read i lt).mp b
    exact ⟨k,(H.ring.mul_lt _ _ _ nz).mp lt,rfl⟩
  · rintro ⟨k,lt,rfl⟩
    exact (read _ ((H.ring.mul_lt _ _ _ nz).mpr lt)).mpr
      ⟨k,H.ring.trans (H.ring.le_of_lt lt) hp.four_bound,rfl⟩

theorem jump_radix (hp : H.lenOps.Jump (H.ring.mulFn j (H.ring.emb 4)) p) :
    H.ring.Radix p := by
  let r := H.ring
  obtain ⟨u,bound,read⟩ := grid H hp
  have eq : r.addFn (r.mulFn u (r.emb 16)) (r.emb 1) = r.addFn (r.mulFn (r.emb 1) p) u := by
    apply bit_ext_all H
    intro i
    rw [bit_append H (jump16 H) ((r.lt_emb _ _).mpr (by decide)),
      bit_append H hp bound,jump_bit H H.lenOps.jump_zero,read]
    constructor
    · rintro (e | ⟨k,ek,hk⟩)
      · rcases r.lt_or_eq_of_le (r.least j) with lt|eq
        · exact Or.inl ⟨_,lt,(r.zero_mul _).trans e.symm⟩
        · exact Or.inr ⟨_,by rw [← eq,r.zero_mul,r.zero_add,e],
            (jump_bit H H.lenOps.jump_zero _).mpr rfl⟩
      · obtain ⟨s,lt,rfl⟩ := (read k).mp hk
        have f : r.mulFn (r.addFn s (r.emb 1)) (r.emb 4) = i := by
          rw [r.add_mul,r.one_mul]
          exact ek
        rcases r.lt_or_eq_of_le (r.discrete lt) with lt'|eq
        · exact Or.inl ⟨_,lt',f⟩
        · exact Or.inr ⟨_,by rw [r.zero_add,← eq]; exact f,
            (jump_bit H H.lenOps.jump_zero _).mpr rfl⟩
    · have lower (k : D) (le : R.le k j) (e : r.mulFn k (r.emb 4) = i) :
          i = r.emb 0 ∨ ∃ t, r.addFn t (r.emb 4) = i ∧ Bit R u t := by
        by_cases z : k = r.emb 0
        · exact Or.inl (e.symm.trans (by rw [z,r.zero_mul]))
        obtain ⟨s,h⟩ := (r.le_iff ..).mp ((r.one_le_iff _).mpr z)
        rw [r.add_comm] at h
        rw [← h,r.add_mul,r.one_mul] at e
        rw [← h] at le
        exact Or.inr ⟨_,e,(read _).mpr ⟨s,(r.lt_iff ..).mpr le,rfl⟩⟩
      rintro (⟨k,lt,e⟩ | ⟨k,ek,b⟩)
      · exact lower k (r.le_of_lt lt) e
      · rw [(jump_bit H H.lenOps.jump_zero k).mp b,r.zero_add] at ek
        exact lower j (r.refl _) ek
  refine ⟨jump_pow H hp,u,?_⟩
  have v : r.emb 16 = r.addFn (r.emb 15) (r.emb 1) := (r.add_emb 15 1).symm
  rw [r.one_mul,v,r.mul_add,r.mul_one,r.mul_comm u,r.add_assoc,r.add_comm u,
    ← r.add_assoc,r.add_comm _ (r.emb 1)] at eq
  exact (r.add_cancel eq).symm

end SIT.Sharp
