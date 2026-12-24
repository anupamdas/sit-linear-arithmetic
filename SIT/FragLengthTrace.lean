import SIT.FragCountDef

/-!
# A geometric certificate for binary length in the original language

A marked power p carries one field, the residue of the quotient
of T by p, modulo p. If p=2^j this field uses digits [j,2j).
At the preceding marked power q we have p=q² or p=2q², so that all
earlier fields fit below p. Every condition in Certificate is in
ordinary semiring arithmetic.
-/
namespace SIT.FragLengthGraph
open Semantics FragBuss FragMask FragDef
variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i)

def Mark (m p : D) : Prop :=
  ∃ q r, H.ring.addFn (H.ring.mulFn q (H.ring.mulFn (H.ring.emb 2) p)) r = m ∧
    H.ring.LT r (H.ring.mulFn (H.ring.emb 2) p) ∧ R.le p r

def Field (t p j : D) : Prop :=
  ∃ q r, H.ring.addFn (H.ring.mulFn (H.ring.addFn (H.ring.mulFn q p) j) p) r = t ∧
    H.ring.LT r p ∧ H.ring.LT j p

def Link (p a q b : D) : Prop :=
  (p = H.ring.mulFn q q ∧ a = H.ring.addFn b b) ∨
  (p = H.ring.mulFn (H.ring.emb 2) (H.ring.mulFn q q) ∧
    a = H.ring.addFn (H.ring.addFn b b) (H.ring.emb 1))

def Good (m t : D) : Prop :=
  ∀ p, H.ring.Pow p → Mark H m p →
    ∃ a, Field H t p a ∧ ((p = H.ring.emb 1 ∧ a = H.ring.emb 0) ∨
      ∃ q b, H.ring.Pow q ∧ H.ring.LT q p ∧ Mark H m q ∧ Field H t q b ∧ Link H p a q b)

def Certificate (j p : D) : Prop :=
  ∃ m t, H.ring.Pow p ∧ Mark H m p ∧ Field H t p j ∧ Good H m t

/-- An internal invariant that uses length, only for the construction. -/
def Exact (m t : D) : Prop :=
  ∀ k, R.le k (R.len m) → bit H m k →
    (∃ p, R.le p m ∧ H.lenOps.Jump k p ∧ Field H t p k) ∧
    (k = R.zero ∨ ∃ l, R.le l (R.len m) ∧ H.ring.LT l k ∧ bit H m l ∧ R.half k = l)

/-- A completed certificate through j. -/
def Built (x j : D) : Prop :=
  ∃ p, R.le p (FragCount.cap R x) ∧ H.lenOps.Jump j p ∧
    ∃ m, R.le m (H.ring.mulFn (H.ring.emb 2) p) ∧
      H.ring.LT m (H.ring.mulFn (H.ring.emb 2) p) ∧ bit H m j ∧
    ∃ t, R.le t (H.ring.mulFn p p) ∧ H.ring.LT t (H.ring.mulFn p p) ∧ Exact H m t

variable {H} {m t j k p q a b x : D}

theorem Mark.bit_iff (h : H.lenOps.Jump j p) : Mark H m p ↔ bit H m j := by
  refine ⟨fun w => ⟨_,h,w⟩,?_⟩
  rintro ⟨q,hq,w⟩
  exact hq.unique h ▸ w

theorem Field.unique (u : Field H t p a) (v : Field H t p b) : a = b := by
  obtain ⟨_,_,e,l,r⟩ := u
  obtain ⟨_,_,e',l',r'⟩ := v
  exact (H.ring.division_unique (H.ring.division_unique (e.trans e'.symm) l l').1 r r').2

theorem Field.bound (u : Field H t p a) : R.le a p := by
  obtain ⟨_,_,_,_,r⟩ := u
  exact H.ring.le_of_lt r

variable (H) (hi : 1 ≤ i)
include hi

theorem link_iff (hp : H.lenOps.Jump j p) (hq : H.lenOps.Jump k q)
    (e : R.half j = k) : Link H p j q k := by
  have hsq : H.lenOps.Jump (H.ring.addFn k k) (H.ring.mulFn q q) := by
    rw [H.add_eq,H.mul_eq]; exact H.jump_mul hi hq hq
  rcases (H.half_iff k j).mp e.symm with u|u
  · rw [← H.add_eq] at u
    exact Or.inl ⟨hp.unique (u ▸ hsq),u.symm⟩
  · have w : H.ring.addFn (H.ring.addFn k k) (H.ring.emb 1) = j := by
      rw [H.add_eq,H.add_eq,H.emb_one]; exact u
    exact Or.inr ⟨hp.unique (w ▸ hsq.double),w.symm⟩

theorem link_jump (l : Link H p a q b) (g : H.lenOps.Jump b q) : H.lenOps.Jump a p := by
  have h : H.lenOps.Jump (H.ring.addFn b b) (H.ring.mulFn q q) := by
    rw [H.add_eq,H.mul_eq]; exact H.jump_mul hi g g
  rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact h.double

variable {H}
theorem Exact.good (e : Exact H m t) : Good H m t := by
  intro p hp u
  obtain ⟨j,hj⟩ := H.pow_jump hi hp
  have b := (Mark.bit_iff hj).mp u
  obtain ⟨⟨s,_,hs,f⟩,d⟩ := e j (H.ring.le_of_lt (bit_length H b)) b
  obtain rfl := hs.unique hj
  refine ⟨_,f,?_⟩
  rcases d with rfl|⟨k,lk,lt,bk,u⟩
  · have h := H.lenOps.jump_zero
    rw [H.emb_zero] at h
    exact Or.inl ⟨hs.unique h,H.emb_zero.symm⟩
  · obtain ⟨q,_,hq,fq⟩ := (e k lk bk).1
    exact Or.inr ⟨q,k,H.jump_pow hi hq,(hq.lt_iff hs).mpr lt,(Mark.bit_iff hq).mpr bk,
      fq,link_iff H hi hs hq u⟩

theorem Built.cert (g : Built H x j) (hp : H.lenOps.Jump j p) : Certificate H j p := by
  obtain ⟨q,_,hq,m,_,_,b,t,_,_,e⟩ := g
  obtain ⟨r,_,hr,f⟩ := (e j (H.ring.le_of_lt (bit_length H b)) b).1
  obtain rfl := hp.unique hr
  exact ⟨m,t,H.jump_pow hi hp,(Mark.bit_iff hp).mpr b,f,e.good hi⟩

theorem Field.keep (f : Field H t q k) (hq : H.ring.Pow q) (hp : H.ring.Pow p)
    (l : R.le (H.ring.mulFn q q) p) (j : D) :
    Field H (H.ring.addFn (H.ring.mulFn j p) t) q k := by
  obtain ⟨s,hs⟩ := H.pow_jump hi hq
  obtain ⟨a,e⟩ := FragScale.pow_dvd H.ring ((H.ind.weak hi) _ FragScale.shape FragScale.fresh)
    (H.jump_pow hi (H.jump_mul hi hs hs)) hp (by rwa [← H.mul_eq])
  rw [← H.mul_eq q] at e
  obtain ⟨u,r,eq,h1,h2⟩ := f
  refine ⟨H.ring.addFn (H.ring.mulFn j a) u,r,?_,h1,h2⟩
  rw [H.ring.add_mul _ u q,H.ring.add_assoc _ _ k,H.ring.add_mul,H.ring.add_assoc,eq,
    H.ring.mul_assoc (H.ring.mulFn j a),H.ring.mul_assoc j,H.ring.mul_comm a,e]

end SIT.FragLengthGraph
