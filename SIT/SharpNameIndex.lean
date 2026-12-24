import SIT.SharpSize
import SIT.SharpCapacity

/-!
# Unary names in arbitrary level-zero models

A name with i ticks has raw part 16^i. Its ordinary token length is i+1.
The MSP prefixes of i are again actual names, and the arithmetic digit
operation on prefixes agrees with the ordinary word operation.
-/
namespace SIT.Sharp.Names
open FragBuss Semantics Words
variable {m : World} {w u v : m.R.Word} {i j : m.D} {b : Bool}

def Index (m : World) (w : m.R.Word) (i : m.D) : Prop :=
  w.isName ∧ m.h.lenOps.Jump (m.R.mulFn i (m.R.emb 4)) w.raw

theorem Index.exists_index (h : w.isName) : ∃ i, Index m w i := by
  obtain ⟨i,hi⟩ := radix_jump (m:=m) (FragWord.Word.isName.radix_raw m.ind h)
  exact ⟨i,h,hi⟩

theorem Index.unique (h : Index m w i) (g : Index m w j) : i=j :=
  h.2.four_unique g.2

theorem Index.inj (h : Index m w i) (g : Index m u i) : w=u :=
  h.1.raw_ext g.1 (h.2.unique g.2)

theorem Index.size (h : Index m w i) : m.h.size w = m.O.succ i := by
  have t := h.2.shift16
  rw [m.R.mul_comm (m.R.emb 16),h.1,m.h.add_eq,m.h.emb_one] at t
  exact m.h.size_of_jump t

theorem Index.bound (h : Index m w i) : m.O.le i (m.O.len w.code) :=
  m.h.discrete.trans (le_add m.h i m.O.one) (h.size ▸ size_bound w : m.O.le (m.O.succ i) _)

theorem Index.iff : Index m w i ↔ w.isName ∧ m.h.size w = m.O.succ i := by
  refine ⟨fun h => ⟨h.1,h.size⟩,?_⟩
  rintro ⟨h,e⟩
  obtain ⟨j,t⟩ := Index.exists_index (m:=m) h
  have eq : j=i := m.h.discrete.add_cancel (t.size.symm.trans e)
  exact eq ▸ t

theorem Index.standard (m : World) (k : Nat) :
    Index m (m.R.word (varWord k)) (m.R.emb k) := by
  apply Index.iff.mpr
  refine ⟨FragWord.Word.var_name m.ind m.R k,?_⟩
  rw [size_word]
  rw [varWord_length,varLen]
  rw [Functional.Ops.succ,← m.h.emb_one,← m.h.add_eq,m.R.add_emb]

theorem Index.zero (m : World) : Index m (m.R.word [.v]) m.O.zero := by
  rw [← m.h.emb_zero]
  exact Index.standard m 0

theorem Index.zero_iff (h : Index m w i) : w = m.R.word [.v] ↔ i=m.O.zero :=
  ⟨fun e => h.unique (e.symm ▸ Index.zero m),fun e => h.inj (e.symm ▸ Index.zero m)⟩

theorem Index.down (h : Index m w i) (le : m.O.le j i) :
    ∃ u, Index m u j := by
  have hi := h.2
  have bd : m.O.le (m.R.mulFn j (m.R.emb 4)) (m.O.len w.raw) := by
    change m.O.le _ (m.h.lenOps.len w.raw)
    rw [hi.2]
    exact m.R.trans (m.R.mul_le_mul_right _ le) (m.R.le_add_right _ _)
  obtain ⟨p,hp⟩ := m.h.lenOps.jump_exists m.h.open_length (x:=w.raw) bd
  exact ⟨FragWord.Word.mkName m.ind p (jump_radix m.h hp),rfl,hp⟩

theorem Index.prefix (h : Index m w i) (k : m.D) :
    ∃ u, Index m u (m.O.msp i k) := h.down (msp_le m.h i k)

def twice {D : Type} (R : Ops D) (b : Bool) (i : D) :=
  if b then R.succ (R.add i i) else R.add i i

theorem Index.digit (h : Index m w i) (d : RingOps.Word.digitName b w u) :
    Index m u (twice m.O b i) := by
  refine ⟨d.2.1,?_⟩
  rw [← d.2.2]
  cases b with
  | false =>
    change m.h.lenOps.Jump (m.R.mulFn (m.O.add i i) (m.R.emb 4)) (m.R.mulFn w.raw w.raw)
    rw [← m.h.add_eq,m.R.add_mul,m.h.add_eq,m.h.mul_eq w.raw]
    exact jump_mul m.h h.2 h.2
  | true =>
    have hs := size_jump w
    rw [h.size] at hs
    change m.h.lenOps.Jump (m.R.mulFn (m.O.add (m.O.add i i) m.O.one) (m.R.emb 4))
      (m.R.mulFn w.raw w.scale)
    rw [m.h.discrete.add_assoc,← m.h.add_eq,m.R.add_mul,m.h.add_eq,m.h.mul_eq w.raw]
    exact jump_mul m.h h.2 hs

theorem Index.digit_iff (h : Index m w i) (g : Index m u j) :
    RingOps.Word.digitName b w u ↔ j = twice m.O b i := by
  refine ⟨fun d => g.unique (h.digit d),fun e => ?_⟩
  obtain ⟨v,hv⟩ := FragWord.Word.digitName.total m.ind h.1 b
  exact ((h.digit hv).inj (e ▸ g)) ▸ hv

end SIT.Sharp.Names
