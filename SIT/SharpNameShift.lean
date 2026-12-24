import SIT.SharpNamePrint

/-! The literal bit reader splits at the first digit even when the
remaining number of digits is nonstandard. -/
namespace SIT.Sharp.Names.Layout
open FragBuss FragDef Semantics Words
noncomputable section
variable {m : World} {z b r i k u v j a s x y p q : m.D} {d : Bool} {L : Layout}
  {ts : List Tok}

theorem Chunk.start : Chunk m ts (m.R.emb 0) x ↔ Bit m.O (m.R.word ts).raw x := by
  constructor
  · rintro ⟨j,_,e,h⟩
    rw [m.R.zero_add] at e
    exact e ▸ h
  · intro h
    exact ⟨x,(m.h.discrete.total _ _).resolve_right (bit_lt m.h h),m.R.zero_add _,h⟩

private theorem chunk_shift (e : m.R.addFn s j = x) :
    Chunk m ts (m.R.addFn s p) x ↔ Chunk m ts p j := by
  unfold Chunk
  rw [← e]
  apply exists_congr
  intro k
  rw [m.R.add_assoc]
  exact and_congr_right (fun _ => and_congr_left (fun _ =>
    ⟨m.R.add_left_cancel,congrArg (m.R.addFn s)⟩))

theorem Piece.lower (h : L.Piece m i k a x) : m.O.le (offset m a) x := by
  have f {u : List Tok} : Chunk m u (offset m a) x → m.O.le (offset m a) x :=
    fun ⟨j,_,e,_⟩ => (m.R.le_iff ..).mpr ⟨j,e⟩
  exact h.elim (fun v => f v.2) (fun v => v.2.elim (fun w => f w.2) (fun w => f w.2))

private theorem offset_add (m : World) (p q : m.D) :
    offset m (m.R.addFn p q) = m.R.addFn (offset m p) (offset m q) :=
  m.R.add_mul _ _ _

theorem Piece.start (hi : i ≠ m.O.zero) (hd : d = true ↔ Bit m.O i m.O.zero) :
    L.Piece m i m.O.zero (m.R.emb 0) x ↔ Bit m.O (m.R.word (L.head d)).raw x := by
  have ne : m.O.len i ≠ m.O.zero := mt (len_zero_iff m.h i).mp hi
  have h : ¬ m.O.le (m.O.len i) m.O.zero :=
    fun t => ne (m.h.discrete.antisymm t (m.h.discrete.least _))
  simp only [Piece,offset,m.R.zero_mul,Chunk.start,Ne.symm ne,false_and,false_or,h,true_and,← hd]
  cases d <;> simp

private theorem bit_succ (m : World) (i k : m.D) :
    Bit m.O i (m.O.succ k) ↔ Bit m.O (m.O.half i) k := by
  have e : m.O.half i = m.O.msp i m.O.one := by
    rw [← m.h.discrete.succ_zero,m.h.toBasic.msp_succ,m.h.toBasic.msp_zero]
  rw [e,bit_msp m.h,Functional.Ops.succ,m.h.discrete.add_comm]

theorem Piece.shift (hi : i ≠ m.O.zero) (e : m.R.addFn (offset m s) j = x) :
    L.Piece m i (m.O.succ k) (m.R.addFn s a) x ↔ L.Piece m (m.O.half i) k a j := by
  have eq : (m.O.succ k = m.O.succ (m.O.len (m.O.half i))) ↔ k=m.O.len (m.O.half i) :=
    ⟨m.h.discrete.add_cancel,congrArg m.O.succ⟩
  have le : m.O.le (m.O.succ (m.O.len (m.O.half i))) (m.O.succ k) ↔
      m.O.le (m.O.len (m.O.half i)) k := (m.h.discrete.add_le ..).symm
  simp only [Piece,← len_half m.h hi,eq,le,offset_add,chunk_shift e,bit_succ]

private theorem shrink (hi : i ≠ m.O.zero) (le : m.O.le (m.O.len i) b) :
    m.O.le (m.O.len (m.O.half i)) b := by
  rw [← len_half m.h hi] at le
  exact m.h.discrete.trans (le_add m.h _ _) le

variable (g : Budget.Block m.h (m.O.len z) b r)
include g

theorem Read.start (L : Layout) (x : m.D) :
    L.Read m z b r m.O.zero x ↔ Bit m.O (m.R.word L.tail).raw x := by
  rw [Read.iff g (by rw [m.h.len_zero]; exact m.h.discrete.least _),m.h.len_zero]
  have p : L.Piece m m.O.zero m.O.zero (m.R.emb 0) x ↔ Bit m.O (m.R.word L.tail).raw x := by
    simp only [Piece,m.h.len_zero,m.h.discrete.refl,offset,m.R.zero_mul,Chunk.start,not_true_eq_false,and_true,true_and,false_and,or_false]
  constructor
  · rintro ⟨k,hk,a,ha,e⟩
    have zk := m.h.discrete.antisymm hk (m.h.discrete.least _)
    subst k
    rw [ha.unique g (m.h.discrete.least _) (Place.zero g L _)] at e
    exact p.mp e
  · intro h
    exact ⟨_,m.h.discrete.refl _,_,Place.zero g L _,p.mpr h⟩

theorem Read.digit (L : Layout) (hi : i ≠ m.O.zero) (le : m.O.le (m.O.len i) b)
    (hd : d=true ↔ Bit m.O i m.O.zero) (x : m.D) :
    L.Read m z b r i x ↔ Bit m.O (m.R.word (L.head d)).raw x ∨
      ∃ j, m.R.addFn (offset m (m.R.emb (L.head d).length)) j = x ∧
        L.Read m z b r (m.O.half i) j := by
  have sl := shrink hi le
  rw [Read.iff g le]
  constructor
  · rintro ⟨k,hk,a,ha,hp⟩
    by_cases zz : k=m.O.zero
    · subst k
      rw [ha.unique g (m.h.discrete.least _) (Place.zero g L _)] at hp
      exact Or.inl ((Piece.start hi hd).mp hp)
    obtain ⟨n,rfl⟩ := m.h.discrete.predecessor zz
    have nk : m.O.le n (m.O.len (m.O.half i)) := by
      rw [← len_half m.h hi] at hk
      exact (m.h.discrete.add_le ..).mpr hk
    obtain ⟨t,ft⟩ := Place.total g L (m.O.half i) (m.h.discrete.trans nk sl)
    have up := m.h.discrete.trans hk le
    rw [ha.unique g up (ft.shift g up hd)] at hp
    have lower := hp.lower
    rw [offset_add] at lower
    obtain ⟨j,e⟩ := (m.R.le_iff ..).mp (m.R.trans (m.R.le_add_right ..) lower)
    exact Or.inr ⟨j,e,(Read.iff g sl).mpr ⟨n,nk,t,ft,(Piece.shift hi e).mp hp⟩⟩
  · rintro (h | ⟨j,e,h⟩)
    · exact ⟨_,m.h.discrete.least _,_,Place.zero g L _,(Piece.start hi hd).mpr h⟩
    obtain ⟨k,hk,a,ha,hp⟩ := (Read.iff g sl).mp h
    have nk : m.O.le (m.O.succ k) (m.O.len i) := by
      rw [← len_half m.h hi]
      exact (m.h.discrete.add_le ..).mp hk
    exact ⟨_,nk,_,ha.shift g (m.h.discrete.trans nk le) hd,(Piece.shift hi e).mpr hp⟩

theorem Size.unique (le : m.O.le (m.O.len i) b)
    (h : L.Size m z b r i a) (t : L.Size m z b r i s) : a=s := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := t
  rw [hu.unique g le hv]

theorem Size.start (L : Layout) : L.Size m z b r m.O.zero (m.R.emb L.tail.length) := by
  unfold Size
  rw [m.h.len_zero]
  exact ⟨_,Place.zero g L _,m.R.zero_add _⟩

theorem Size.digit (hi : i ≠ m.O.zero) (le : m.O.le (m.O.len i) b)
    (hd : d=true ↔ Bit m.O i m.O.zero) (h : L.Size m z b r (m.O.half i) a) :
    L.Size m z b r i (m.R.addFn (m.R.emb (L.head d).length) a) := by
  obtain ⟨u,hu,rfl⟩ := h
  rw [← len_half m.h hi] at le
  unfold Size
  rw [← len_half m.h hi]
  exact ⟨_,hu.shift g le hd,m.R.add_assoc _ _ _⟩

end
end SIT.Sharp.Names.Layout
