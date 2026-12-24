import Blocks.LengthSpec

/-!
# Absolute checks for powers, marks, fields and links

Every missing odd divisor is recoverable by a most-significant-part
operation at the first set bit. The quotient and remainder witnesses
for the two kinds of fields are similarly forced.
-/
namespace Blocks.Domain
open SIT SIT.Semantics SIT.FragBuss SIT.FragLengthGraph SIT.Sharp Blocks.Geometric

variable {D : Type} {R : Ops D} (U : Domain R) (H : R.Models 0)
  {m t q p j a k : D}

theorem succ {x : D} (hx : U.mem x) : U.mem (R.succ x) :=
  U.add hx U.one

theorem has_jump (hp : H.lenOps.Jump j p) (le : R.le p m) (hm : U.mem m) : U.mem p := by
  obtain ⟨⟨u,rfl,e⟩,he⟩ := (jump_succ H).mp hp
  apply U.succ
  exact U.jump hm le (he.trans (congrArg R.succ e.symm))

theorem index (hp : H.lenOps.Jump j p) (u : U.mem p) : U.mem j := by
  obtain ⟨⟨v,rfl,rfl⟩,_⟩ := (jump_succ H).mp hp
  exact U.len (U.diff U.one u (H.discrete.add_comm _ _))

theorem marked_power (hm : U.mem m) (pw : H.ring.Pow p) (mk : Mark H m p) :
    U.mem p := by
  obtain ⟨j,hp⟩ := pow_jump H pw
  exact U.has_jump H hp ((hp.le_iff _).mpr (bit_lt H ((mark_bit H hp).mp mk))) hm

theorem power (p : U.El) : Power U.ops p ↔ H.ring.Pow p.val := by
  constructor
  · rintro ⟨nz,test⟩
    have ne : p.val ≠ R.zero := fun e => nz (Subtype.ext e)
    obtain ⟨i,le,b,low⟩ := first_bit H ne
    obtain ⟨z,_,hz,_⟩ := H.bit_power le
    have zm := U.has_jump H hz ((hz.le_iff _).mpr (bit_lt H b)) p.2
    have im := U.index H hz zm
    have eq := div_of_low H hz low
    have pass := test ⟨_,U.msp p.2 im⟩ ⟨⟨z,zm⟩,Subtype.ext eq⟩
    have one : R.msp p.val i = R.one := by
      rcases pass with e|⟨v,e⟩
      · exact congrArg Subtype.val e
      · exfalso
        apply (even_msp_iff H).mp _ b
        exact ⟨v.val,by rw [H.ring.two_mul,H.add_eq]; exact congrArg Subtype.val e⟩
    rw [one,H.discrete.mul_comm,H.discrete.mul_one] at eq
    exact eq ▸ jump_pow H hz
  · rintro ⟨nz,test⟩
    refine ⟨fun e => nz ((congrArg Subtype.val e).trans H.emb_zero.symm),?_⟩
    rintro x ⟨y,e⟩
    rcases test x.val ⟨y.val,(H.mul_eq ..).trans (congrArg Subtype.val e)⟩ with he|⟨u,hu⟩
    · exact Or.inl (Subtype.ext (he.trans H.emb_one))
    · rw [H.ring.two_mul,H.add_eq] at hu
      have g := (H.half_iff ..).mpr (Or.inl hu)
      rw [g] at hu
      exact Or.inr ⟨U.ops.half x,Subtype.ext hu⟩

theorem division (hp : H.lenOps.Jump j p) (hm : U.mem m) (up : U.mem p)
    (e : H.ring.addFn (H.ring.mulFn q p) t = m) (lt : H.ring.LT t p) :
    U.mem q ∧ U.mem t := by
  have eq := msp_by_rem H hp e lt
  have hq : U.mem q := eq ▸ U.msp hm (U.index H hp up)
  rw [H.add_eq,H.mul_eq] at e
  exact ⟨hq,U.diff (U.mul hq up) hm e⟩

theorem marked (m p : U.El) (pw : H.ring.Pow p.val) :
    Marked U.ops m p ↔ Mark H m.val p.val := by
  constructor
  · rintro ⟨x,y,h,lt,le⟩
    refine ⟨x.val,y.val,?_,?_,le⟩
    · rw [H.ring.two_mul,H.add_eq,H.add_eq,H.mul_eq]
      exact congrArg Subtype.val h
    · rw [H.ring.two_mul,H.add_eq]
      exact lt
  · rintro ⟨x,y,h,lt,le⟩
    obtain ⟨i,hp⟩ := pow_jump H pw
    have pd : U.mem (H.ring.mulFn (H.ring.emb 2) p.val) := by
      rw [H.ring.two_mul,H.add_eq]
      exact U.add p.2 p.2
    obtain ⟨ux,uy⟩ := U.division H hp.double m.2 pd h lt
    refine ⟨⟨x,ux⟩,⟨y,uy⟩,Subtype.ext ?_,?_,le⟩
    · rw [H.ring.two_mul,H.add_eq,H.add_eq,H.mul_eq] at h
      exact h
    · rw [H.ring.two_mul,H.add_eq] at lt
      exact lt

theorem field_mem (ht : U.mem t) (hp : U.mem p) (pw : H.ring.Pow p) (hv : Field H t p a) :
    U.mem a := by
  obtain ⟨j,hj⟩ := pow_jump H pw
  obtain ⟨x,y,h,lt,la⟩ := hv
  exact (U.division H hj (U.division H hj ht hp h lt).1 hp rfl la).2

theorem field (t p a : U.El) (pw : H.ring.Pow p.val) :
    Value U.ops t p a ↔ Field H t.val p.val a.val := by
  constructor
  · rintro ⟨q,r,e,l,k⟩
    refine ⟨q.val,r.val,?_,l,k⟩
    simp only [H.add_eq,H.mul_eq]
    exact congrArg Subtype.val e
  · rintro ⟨q,r,e,l,k⟩
    obtain ⟨j,hj⟩ := pow_jump H pw
    obtain ⟨u,hr⟩ := U.division H hj t.2 p.2 e l
    obtain ⟨hq,_⟩ := U.division H hj u p.2 rfl k
    simp only [H.add_eq,H.mul_eq] at e
    exact ⟨⟨q,hq⟩,⟨r,hr⟩,Subtype.ext e,l,k⟩

theorem link (p a q b : U.El) :
    Geometric.Step U.ops p a q b ↔ Link H p.val a.val q.val b.val := by
  simp only [Geometric.Step,Link,H.ring.two_mul,H.add_eq,H.mul_eq,H.emb_one,Subtype.ext_iff]
  rfl

end Blocks.Domain

