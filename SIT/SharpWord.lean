import SIT.SharpOneHot
import SIT.SharpModal

/-!
# Ordinary word streams at level zero

The word algebra only needs products and ratios of radix powers and
division with a radix divisor.  MSP supplies the division.  The
equivalence of the power test with length jumps supplies the first two
laws.  These are enough to use the old word stream and its agreement
with the finite Hilbert calculus.
-/
namespace SIT.Sharp
open FragBuss FragModal Semantics Form Words
noncomputable section

section
variable {D : Type} {M : Str D}

private theorem ring_unique (r s : RingOps M) : r = s := by
  have a : r.addFn = s.addFn :=
    funext fun x => funext fun y => (r.add_iff ..).mp ((s.add_iff ..).mpr rfl)
  have b : r.mulFn = s.mulFn :=
    funext fun x => funext fun y => (r.mul_iff ..).mp ((s.mul_iff ..).mpr rfl)
  have c : r.emb = s.emb := by
    funext n
    induction n with
    | zero => exact (s.zero _).mp ((r.zero _).mpr rfl)
    | succ i ih =>
      apply (s.succ _ _).mp
      rw [← ih]
      exact (r.succ _ _).mpr rfl
  cases r with | mk r _ _ =>
    cases s with | mk s _ _ =>
      cases r
      cases s
      cases c
      cases a
      cases b
      rfl

variable (R : RingOps M) {s t : D}

private theorem radixMul (mul : ∀ {x y}, R.Pow x → R.Pow y → R.Pow (R.mulFn x y))
    (hx : R.Radix s) (hy : R.Radix t) : R.Radix (R.mulFn s t) := by
  refine ⟨mul hx.1 hy.1, ?_⟩
  obtain ⟨u, hu⟩ := hx.2
  obtain ⟨v, hv⟩ := hy.2
  refine ⟨R.addFn v (R.mulFn u t), ?_⟩
  rw [hu, R.add_mul, R.one_mul, R.mul_assoc, R.mul_add, ← R.add_assoc, ← hv]

private theorem radixDiv (hs : R.Radix s) (ht : R.Radix t) (q : D)
    (hq : R.Pow q) (eq : R.mulFn s q = t) : R.Radix q := by
  refine ⟨hq,?_⟩
  obtain ⟨u,hu⟩ := hs.2
  obtain ⟨v,hv⟩ := ht.2
  rw [hu, R.add_mul, R.one_mul, R.mul_assoc, hv] at eq
  have nz : R.emb 15 ≠ R.emb 0 := fun e => absurd (R.inj e) (by decide)
  have hle : M.le (R.mulFn u q) v := by
    apply (R.mul_le _ _ _ nz).mp
    rw [R.mul_comm _ (R.emb 15), R.mul_comm v (R.emb 15)]
    apply (R.add_le_left _ _ (R.emb 1)).mp
    rw [← eq]
    exact (R.add_le _ _ _).mpr ((R.one_le_iff q).mpr hq.1)
  obtain ⟨w,hw⟩ := (R.le_iff _ _).mp hle
  refine ⟨w,R.add_cancel (z := R.mulFn (R.emb 15) (R.mulFn u q)) ?_⟩
  rw [eq,R.add_assoc,← R.mul_add,R.add_comm w,hw]

private theorem blockDiv {a q : D} (ha : R.LT a (R.mulFn s t))
    (low : M.le (R.mulFn q s) a) (hi : ¬ M.le (R.mulFn (R.addFn q (R.emb 1)) s) a) :
    ∃ b c, R.LT b s ∧ R.LT c t ∧ a = R.block s b c := by
  obtain ⟨b,hb⟩ := (R.le_iff _ _).mp low
  have h : R.LT b s := by
    rw [R.add_mul, R.one_mul, ← hb,R.add_le_left] at hi
    exact hi
  have eq : a = R.block s b q := by rw [R.block_division,hb]
  exact ⟨b,q,h,(R.block_lt_iff h).mp (eq ▸ ha),eq⟩

end

theorem World.ind (m : World) : FragWord.Laws m.M where
  mul R := by
    rw [ring_unique R m.R]
    exact radixMul _ (pow_mul m.h)
  split R := by
    rw [ring_unique R m.R]
    intro x y hx hy h
    obtain ⟨q,hq,e⟩ := pow_split m.h hx.1 hy.1 h
    exact ⟨q,radixDiv _ hx hy q hq e,e⟩
  block R := by
    rw [ring_unique R m.R]
    intro s t a hs ha
    obtain ⟨j,hj⟩ := pow_jump m.h hs.1
    obtain ⟨lo,hi⟩ := msp_div m.h hj a
    apply blockDiv m.R (q := m.O.msp a j) ha
    · rw [m.h.mul_eq]
      exact lo
    · rw [m.h.mul_eq,m.h.add_eq,m.h.emb_one]
      exact hi
abbrev World.stream (m : World) := FragWord.stream m.R m.ind

/-- The functional arguments represent ordinary words, with the
sentinel and separation symbols of the original proof encoding. -/
abbrev Family := ∀ m : World, Lines.Labels m.R.Word

def ordinary (L : Family) : Relation :=
  fun m p a => ∃ x y : m.R.Word, x.code = p ∧ y.code = a ∧ m.stream.accept (L m) x y

def Agrees (L : Family) :=
  ∀ m : World, Anchors m.R T0 (L m)

namespace ordinary
variable {L : Family}

theorem standard (h : Agrees L) : StandardCodes (ordinary L) := by
  intro m p a
  rw [FragPositive.checkCode,FragCheck.checkCode_iff]
  exact accept_iff m.R m.ind (h m) p a

theorem at_formula (m : World) (p : m.D) (A : Fm) :
    Accept (ordinary L) m p A ↔ ∃ x : m.R.Word,
      x.code = p ∧ m.stream.accept (L m) x (m.R.word (word A)) := by
  constructor
  · rintro ⟨x,y,hx,hy,hp⟩
    have eq := FragWord.Word.code_inj m.ind (hy.trans (m.R.word_code _).symm)
    rw [eq] at hp
    exact ⟨x,hx,hp⟩
  · rintro ⟨x,hx,hp⟩
    exact ⟨x,_,hx,m.R.word_code _,hp⟩

theorem combine (h : Agrees L) : Combine (ordinary L) := by
  intro m A B p q hp hq
  obtain ⟨x,_,hx⟩ := (at_formula m p _).mp hp
  obtain ⟨y,_,hy⟩ := (at_formula m q _).mp hq
  rw [word_imp m.R m.ind (h m)] at hx
  have z := m.stream.accept_mp _ hx hy
    ((h m).form (m.R.word_code _) |>.mpr ⟨B,rfl⟩) (FragWord.word_clean m.R m.ind B)
  exact ⟨_,(at_formula m _ _).mpr ⟨_,rfl,z⟩⟩

theorem sit (h : Agrees L) (c : Representation (ordinary L))
    (replay : ReplayAt (ordinary L) c.test (G c.test)) :
    T0.Proves (imp (Con c.test) (neg (box c.test (Con c.test)))) :=
  c.reads.sit (standard h) (combine h) replay

end ordinary
end
end SIT.Sharp
