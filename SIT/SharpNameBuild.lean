import SIT.SharpNameShift

/-!
# Realisation of name descriptions as ordinary model words

The sole large witness is built by bit comprehension. All bit addresses
are accessible from the original unary index by sharp formulas.
-/
namespace SIT.Sharp.Names.Layout
open FragBuss FragDef Semantics Words FragModal
noncomputable section
variable {m : World} {z b r i k u v j a s x y p q : m.D} {d : Bool} {L : Layout}
  {w w' : m.R.Word}

def rate (L : Layout) := (L.head false).length + (L.head true).length + L.tail.length

variable (g : Budget.Block m.h (m.O.len z) b r)
include g

theorem Size.total (L : Layout) (le : m.O.le (m.O.len i) b) : ∃ a, L.Size m z b r i a := by
  obtain ⟨h,p⟩ := Place.total g L i le
  exact ⟨_,h,p,rfl⟩

theorem Size.bound (le : m.O.le (m.O.len i) b) (h : L.Size m z b r i a) :
    m.O.le a (m.R.mulFn (m.R.emb L.rate) (m.O.succ (m.O.len i))) := by
  obtain ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩ := h
  have lu := m.h.discrete.trans ((tally_law m.h g false i).bound le hu)
    (le_add m.h _ m.O.one)
  have lv := m.h.discrete.trans ((tally_law m.h g true i).bound le hv)
    (le_add m.h _ m.O.one)
  have sl : m.M.le (m.R.emb 1) (m.O.succ (m.O.len i)) := by
    rw [m.h.emb_one]
    exact m.h.discrete.one_le (m.h.discrete.succ_ne_zero _)
  have s := m.R.mul_le_mul_left (m.R.emb L.tail.length) sl
  rw [m.R.mul_one] at s
  rw [rate,← m.R.add_emb,← m.R.add_emb,m.R.add_mul,m.R.add_mul,span,
    m.R.mul_comm u,m.R.mul_comm v]
  exact m.R.add_le_add (m.R.add_le_add (m.R.mul_le_mul_left _ lu)
    (m.R.mul_le_mul_left _ lv)) s

theorem Prints.total (L : Layout) (le : m.O.le (m.O.len i) b) :
    ∃ w, L.Prints m z b r i w := by
  obtain ⟨a,e⟩ := Size.total g L le
  have bd := m.R.mul_le_mul_right (m.R.emb 4) (e.bound g le)
  rw [m.R.mul_comm (m.R.mulFn _ _) (m.R.emb 4),← m.R.mul_assoc,m.R.mul_emb] at bd
  have len := capacity m.h (m.O.succ (m.O.add i i)) (4*L.rate)
  rw [m.h.len_odd] at len
  have big := m.h.discrete.trans (le_add m.h _ m.O.one) len
  rw [← m.h.mul_eq] at big
  have fit := m.h.discrete.trans bd big
  obtain ⟨u,jump⟩ := m.h.lenOps.jump_exists m.h.open_length
    (x:=power m.R (m.R.addFn (m.O.succ (m.O.add i i)) (m.R.emb 2)) (2*(4*L.rate))) fit
  obtain ⟨raw,small,h⟩ := bitComp4 m.h (F:=L.Read m) (Read.defn L m) z b r i fit
  let w : m.R.Word := ⟨u,raw,jump_radix m.h jump,(jump.boundary _).mpr small⟩
  have ew : m.h.size w = a := m.h.size_of_jump jump
  exact ⟨w,by unfold Prints; rw [ew]; exact ⟨e,h⟩⟩

theorem Prints.unique (le : m.O.le (m.O.len i) b)
    (h : L.Prints m z b r i w) (t : L.Prints m z b r i w') : w=w' := by
  have e := h.1.unique g le t.1
  apply word_ext e
  intro u hu
  exact (h.2 _ hu).trans (t.2 _ (by rwa [← e])).symm

theorem Prints.start (L : Layout) : L.Prints m z b r m.O.zero (m.R.word L.tail) :=
  ⟨(size_word m _).symm ▸ Size.start g L,fun x _ => (Read.start g L x).symm⟩

theorem Prints.digit (hi : i ≠ m.O.zero) (le : m.O.le (m.O.len i) b)
    (hd : d=true ↔ Bit m.O i m.O.zero) (h : L.Prints m z b r (m.O.half i) w) :
    L.Prints m z b r i (m.R.word (L.head d) ⋄ w) := by
  refine ⟨by rw [size_cat,size_word]; exact h.1.digit g hi le hd,?_⟩
  intro u hu
  rw [Read.digit g L hi le hd,← size_word m]
  let t := m.R.word (L.head d)
  let s := offset m (m.h.size t)
  change Bit m.O (t ⋄ w).raw u ↔ Bit m.O t.raw u ∨
    ∃ j, m.R.addFn s j=u ∧ L.Read m z b r (m.O.half i) j
  by_cases ge : m.O.le s u
  · obtain ⟨j,rfl⟩ := (m.R.le_iff ..).mp ge
    change m.R.LT (m.R.addFn s j) (offset m (m.h.size (t ⋄ w))) at hu
    rw [size_cat,offset,m.R.add_mul] at hu
    have lt : m.R.LT j (offset m (m.h.size w)) := (m.R.add_lt_left ..).mp hu
    have ng : ¬Bit m.O t.raw (m.R.addFn s j) :=
      fun v => bit_lt m.h v (m.R.trans (((size_jump t).boundary _).mp t.small) ge)
    rw [or_iff_right ng,show s = offset m (m.h.size t) from rfl,bit_right,h.2 j lt]
    exact ⟨fun e => ⟨j,rfl,e⟩,fun ⟨k,e,g⟩ => (m.R.add_left_cancel e) ▸ g⟩
  · rw [bit_left _ _ ge]
    exact ⟨Or.inl,fun e => e.resolve_right (fun ⟨k,h,_⟩ => ge ((m.R.le_iff ..).mpr ⟨k,h⟩))⟩

end
end SIT.Sharp.Names.Layout
