import SIT.SharpBits
import SIT.SharpCarry
import SIT.SharpSearch

/-!
# Powers of two at rank zero

The MSP graph supplies division by a length jump. Carry at the top
position shows that such a number is one-hot. To compare this with the
old relational power test, follow any odd divisor through the shifts by
open induction. In the reverse direction search for the first set bit.
-/
namespace SIT.Sharp
open FragBuss Semantics FragDef
variable {D : Type} {R : Ops D} (H : R.Models 0) {i j p q x y : D}
include H

theorem jump_succ : H.lenOps.Jump j p ↔
    (∃ z, R.succ z = p ∧ R.len z = j) ∧ R.len p = R.succ j := by
  unfold FragLength.Len.Jump
  simp only [H.add_eq,H.len_eq,H.emb_one]
  exact Iff.rfl

theorem msp_div (hp : H.lenOps.Jump j p) (x : D) :
    R.le (R.mul (R.msp x j) p) x ∧ ¬ R.le (R.mul (R.succ (R.msp x j)) p) x := by
  rcases (H.msp_iff x j _).mpr rfl with ⟨⟨_,rfl,h⟩,z⟩|⟨u,_,a,b,l,k⟩
  · rw [z,H.discrete.succ_zero,H.discrete.mul_comm R.zero,H.discrete.mul_comm R.one,
      H.discrete.mul_zero,H.discrete.mul_one]
    exact ⟨H.discrete.least _,(hp.boundary _).mpr h⟩
  · rw [hp.unique ((jump_succ H).mpr ⟨⟨u,rfl,a⟩,b⟩)]
    exact ⟨l,k⟩

theorem msp_eq_of_div (hp : H.lenOps.Jump j p)
    (lo : R.le (R.mul y p) x) (hi : ¬ R.le (R.mul (R.succ y) p) x) : R.msp x j = y := by
  have b := msp_div H hp x
  exact H.discrete.antisymm
    (Classical.byContradiction fun n => hi (H.discrete.trans (H.discrete.mul_mono _
      (H.discrete.discrete n)) b.1))
    (Classical.byContradiction fun n => b.2 (H.discrete.trans (H.discrete.mul_mono _
      (H.discrete.discrete n)) lo))

theorem msp_multiple (hp : H.lenOps.Jump j p) (y : D) : R.msp (R.mul y p) j = y :=
  msp_eq_of_div H hp (H.discrete.refl _) fun h =>
    H.discrete.succ_gt _ (H.discrete.mul_reflect (by simpa only [H.emb_zero] using hp.ne_zero) h)

theorem jump_bit (hp : H.lenOps.Jump j p) (i : D) : Bit R p i ↔ i = j := by
  obtain ⟨⟨z,rfl,hz⟩,e⟩ := (jump_succ H).mp hp
  have top := bit_top H e.symm
  refine ⟨fun b => H.discrete.antisymm ?_ ?_,fun eq => eq.symm ▸ top⟩
  · exact Classical.byContradiction fun n => bit_lt H b (e.symm ▸ H.discrete.discrete n)
  · exact Classical.byContradiction fun n =>
      bit_lt H ((bit_carry_stops H (Or.inr b) n).mp top) (hz.symm ▸ H.discrete.refl _)

theorem msp_block (hp : H.lenOps.Jump j p) (a y : D) (h : R.le i j) :
    R.msp (R.add (R.mul a p) y) i = R.add (R.mul a (R.msp p i)) (R.msp y i) := by
  let d := H.discrete
  refine induct4 H (F := fun p a y j t => R.le t j →
      R.msp (R.add (R.mul a p) y) t = R.add (R.mul a (R.msp p t)) (R.msp y t))
    (fun hp ha hy hj ht => (ht.leS hj).imp ((((ha.mul hp).add hy).msp ht).eqS
      ((ha.mul (hp.msp ht)).add (hy.msp ht)))) p a y j ?_ ?_ i h
  · intro _
    simp only [H.toBasic.msp_zero]
  intro k ih le
  have lt : ¬ R.le j k := fun bad => d.succ_gt _ (d.trans le bad)
  have ev := (bit_even H).mp (mt (jump_bit H hp k).mp (fun e => lt (e ▸ d.refl _)))
  rw [H.toBasic.msp_succ,ih ((d.total k j).resolve_right lt),ev,d.mul_add]
  apply Eq.symm
  apply (H.half_iff _ _).mpr
  have swap (u v : D) : R.add (R.add u v) (R.add u v) = R.add (R.add u u) (R.add v v) := by
    rw [d.add_assoc,← d.add_assoc v,d.add_comm v u,d.add_assoc,d.add_assoc]
  rw [swap]
  rcases (H.half_iff _ _).mp (H.toBasic.msp_succ y k) with e|e
  · exact Or.inl (by rw [e])
  · exact Or.inr (by unfold Functional.Ops.succ at e ⊢; rw [d.add_assoc, e])

theorem bit_block (hp : H.lenOps.Jump j p) (a y : D) (h : ¬ R.le j i) :
    Bit R (R.add (R.mul a p) y) i ↔ Bit R y i := by
  let d := H.discrete
  have ev := (bit_even H).mp (mt (jump_bit H hp i).mp (fun e => h (e ▸ d.refl _)))
  have swap (u v : D) : R.add (R.add u v) (R.add u v) = R.add (R.add u u) (R.add v v) := by
    rw [d.add_assoc,← d.add_assoc v,d.add_comm v u,d.add_assoc,d.add_assoc]
  unfold Bit
  rw [msp_block H hp a y ((d.total i j).resolve_right h),
    msp_block H hp a y (d.discrete h),swap,ev,d.mul_add]
  unfold Functional.Ops.succ
  rw [d.add_assoc (R.add _ _) (R.add _ _) R.one]
  exact ⟨fun e => by rw [← H.add_eq,← H.add_eq _ (R.add _ R.one)] at e
                     exact H.ring.add_left_cancel e,
    fun e => congrArg _ e⟩

theorem bit_mul_low (hp : H.lenOps.Jump j p) (a : D) (h : ¬ R.le j i) :
    ¬ Bit R (R.mul a p) i := by
  have k := bit_block H hp a R.zero h
  rw [H.discrete.add_zero] at k
  exact mt k.mp (bit_zero H _)

theorem bit_ext_all (h : ∀ j, Bit R x j ↔ Bit R y j) : x = y :=
  bit_ext H (n := R.add (R.len x) (R.len y))
    ((H.discrete.le_iff ..).mpr ⟨_,rfl⟩)
    ((H.discrete.le_iff ..).mpr ⟨_,H.discrete.add_comm ..⟩) (fun j _ => h j)

theorem div_of_low (hp : H.lenOps.Jump j p)
    (low : ∀ i, ¬ R.le j i → ¬ Bit R x i) : R.mul (R.msp x j) p = x := by
  apply bit_ext_all H
  intro i
  by_cases h : R.le j i
  · obtain ⟨u,rfl⟩ := (H.discrete.le_iff ..).mp h
    rw [← bit_msp H,← bit_msp H x,msp_multiple H hp]
  · exact iff_of_false (bit_mul_low H hp _ h) (low i h)

theorem jump_of_bit (b : ∀ i, Bit R p i ↔ i = j) : H.lenOps.Jump j p := by
  have h := bit_lt H ((b j).mpr rfl)
  obtain ⟨q,_,hq,_⟩ := H.bit_power ((H.discrete.total j (R.len p)).resolve_right h)
  have e := bit_ext_all H (x := p) (y := q) (fun i => (b i).trans (jump_bit H hq i).symm)
  exact e.symm ▸ hq

theorem jump_mul (hp : H.lenOps.Jump i p) (hq : H.lenOps.Jump j q) :
    H.lenOps.Jump (R.add i j) (R.mul p q) := by
  apply jump_of_bit H
  intro k
  by_cases h : R.le j k
  · obtain ⟨u,rfl⟩ := (H.discrete.le_iff ..).mp h
    rw [← bit_msp H,msp_multiple H hq,jump_bit H hp,H.discrete.add_comm i j]
    exact ⟨fun e => by rw [e],fun e => by
      rw [← H.add_eq,← H.add_eq] at e
      exact H.ring.add_left_cancel e⟩
  · exact iff_of_false (bit_mul_low H hq p h)
      (fun e => h ((H.discrete.le_iff ..).mpr ⟨_,(H.discrete.add_comm j i).trans e.symm⟩))

theorem even_msp_iff : H.ring.Even (R.msp x j) ↔ ¬ Bit R x j := by
  rw [bit_even H]
  constructor
  · rintro ⟨z,ez⟩
    rw [H.ring.two_mul,H.add_eq] at ez
    have eq := (H.half_iff ..).mpr (Or.inl ez)
    rw [H.toBasic.msp_succ,← eq,ez]
  · exact fun e => ⟨_,(H.ring.two_mul _).trans ((H.add_eq ..).trans e.symm)⟩

private theorem even_mul (ha : ¬ H.ring.Even x)
    (h : H.ring.Even (H.ring.mulFn x y)) : H.ring.Even y := by
  let r := H.ring
  have e : ∃ q, r.addFn (r.mulFn (r.emb 2) q) (r.emb 1) = x := by
    refine ⟨R.half x,?_⟩
    change H.ring.addFn (H.ring.mulFn (H.ring.emb 2) _) (H.ring.emb 1) = x
    rw [H.ring.two_mul,H.add_eq,H.add_eq,H.emb_one]
    exact ((H.half_iff _ _).mp rfl).resolve_left (fun k =>
      ha ⟨_,(H.ring.two_mul _).trans ((H.add_eq ..).trans k)⟩)
  obtain ⟨a,rfl⟩ := e
  obtain ⟨c,hc⟩ := h
  change r.mulFn (r.emb 2) c = r.mulFn (r.addFn (r.mulFn (r.emb 2) a) (r.emb 1)) y at hc
  rw [r.add_mul,r.one_mul,r.mul_assoc] at hc
  have hle : R.le (r.mulFn a y) c := by
    apply (r.mul_le_left _ _ _ (show r.emb 2 ≠ r.emb 0 from fun he => absurd (r.inj he) (by decide))).mp
    rw [hc]
    exact r.le_add_right _ _
  obtain ⟨d,hd⟩ := (r.le_iff _ _).mp hle
  rw [← hd,r.mul_add] at hc
  exact ⟨d,r.add_left_cancel hc⟩

theorem jump_pow (hp : H.lenOps.Jump j p) : H.ring.Pow p := by
  refine ⟨hp.ne_zero,?_⟩
  rintro a ⟨b,e⟩
  by_cases ha : H.ring.Even a
  · exact Or.inr ha
  left
  rw [H.mul_eq] at e
  apply (H.ring.dvd_one_iff a).mp
  have top : R.msp p j = R.one := by
    have z := msp_multiple H hp R.one
    rw [H.discrete.mul_comm,H.discrete.mul_one] at z
    exact z
  refine ⟨R.msp b j,?_⟩
  rw [H.mul_eq,H.emb_one,← top]
  refine induct4 H (F := fun p a b j t => R.le t j → R.mul a (R.msp b t) = R.msp p t)
    (fun hp ha hb hj ht => (ht.leS hj).imp ((ha.mul (hb.msp ht)).eqS (hp.msp ht)))
      p a b j ?_ ?_ _ (H.discrete.refl _)
  · intro _
    rw [H.toBasic.msp_zero,H.toBasic.msp_zero,e]
  intro i ih le
  have lt : ¬ R.le j i := fun bad => H.discrete.succ_gt _ (H.discrete.trans le bad)
  have cur := ih ((H.discrete.total i j).resolve_right lt)
  have ev : H.ring.Even (H.ring.mulFn a (R.msp b i)) := by
    rw [H.mul_eq,cur,even_msp_iff H,jump_bit H hp]
    exact fun eq => lt (eq ▸ H.discrete.refl _)
  have es := (bit_even H).mp ((even_msp_iff H).mp (even_mul H ha ev))
  rw [es,H.discrete.mul_add] at cur
  rw [H.toBasic.msp_succ p]
  exact (H.half_iff ..).mpr (Or.inl cur)

theorem first_bit (hx : x ≠ R.zero) :
    ∃ j, R.le j (R.len x) ∧ Bit R x j ∧ ∀ t, ¬ R.le j t → ¬ Bit R x t := by
  obtain ⟨k,hk⟩ := H.discrete.predecessor (mt (len_zero_iff H x).mp hx)
  let Γ := base D
  have h0 : Γ.sat (fun _ => R.zero) () := trivial
  have le : R.le k (R.len x) := (H.discrete.le_iff ..).mpr ⟨_,hk⟩
  obtain ⟨j,hj,b,e⟩ := least H (Γ := Γ.push) (F := fun s t => Bit R s.2 t) (Ctx.assign h0 x)
    (Bit.definable ((Num.last R Γ).lift Γ.push.ext) (Num.last R Γ.push)) le (bit_top H hk)
  exact ⟨j,H.discrete.trans hj le,b,e⟩

theorem pow_jump (hx : H.ring.Pow x) : ∃ j, H.lenOps.Jump j x := by
  obtain ⟨j,le,b,low⟩ := first_bit H (x := x) (by simpa only [H.emb_zero] using hx.1)
  obtain ⟨p,_,hp,_⟩ := H.bit_power le
  have div := div_of_low H hp low
  have unit := (hx.2 (R.msp x j) ⟨p,(H.mul_eq ..).trans div⟩).resolve_right
    (fun e => (even_msp_iff H).mp e b)
  rw [unit,H.emb_one,H.discrete.mul_comm,H.discrete.mul_one] at div
  exact ⟨j,div ▸ hp⟩

theorem pow_mul (hx : H.ring.Pow x) (hy : H.ring.Pow y) :
    H.ring.Pow (H.ring.mulFn x y) := by
  obtain ⟨i,hp⟩ := pow_jump H hx
  obtain ⟨j,hq⟩ := pow_jump H hy
  rw [H.mul_eq]
  exact jump_pow H (jump_mul H hp hq)

theorem pow_split (hx : H.ring.Pow x) (hy : H.ring.Pow y) (le : R.le x y) :
    ∃ q, H.ring.Pow q ∧ H.ring.mulFn x q = y := by
  obtain ⟨i,hp⟩ := pow_jump H hx
  obtain ⟨j,hq⟩ := pow_jump H hy
  obtain ⟨k,rfl⟩ := (H.discrete.le_iff ..).mp ((hp.index_le hq).mp le)
  have bound : R.le k (R.len y) := by
    rw [((jump_succ H).mp hq).2]
    exact H.discrete.trans ((H.discrete.le_iff ..).mpr ⟨i,H.discrete.add_comm ..⟩)
      ((H.discrete.le_iff ..).mpr ⟨_,rfl⟩)
  obtain ⟨q,_,hq',_⟩ := H.bit_power bound
  exact ⟨q,jump_pow H hq',(H.mul_eq ..).trans ((jump_mul H hp hq').unique hq)⟩

end SIT.Sharp
