import Pair.TapeSafe

/-! # Existence of all nonstandard halving rows by one safe recursion -/
namespace Rank.PairScan
open SIT Engine
noncomputable section
variable {m : Engine} {n i j k u z : m.X} {P : m.X → Prop}

namespace Writer

theorem want_slot (f : want n P u i j k z) : z=2*k ∨ z=2*k+1 := by
  rcases f with ⟨_,rfl,_⟩|⟨d,_,_,f⟩
  · exact .inl rfl
  · exact f.imp And.left And.left

theorem read (r : ∀ t, t < 4*n → (Sharp.Bit m.R u t ↔ rule n P t u))
    (l : i ≤ m.R.len n) (a : j < width n i) (c : k+j+1=2*width n i)
    (b : z=2*k ∨ z=2*k+1) :
    Sharp.Bit m.R u z ↔ want n P u i j k z := by
  have t : k < 2*n := by counting [nn j,width_le n i]
  rw [r _ (by rcases b with e|e <;> counting)]
  constructor
  · rintro ⟨d,_,e,_,w,_,v,q,f⟩
    have eq : k=w := by
      rcases lt_trichotomy k w with lt|s|gt
      · rcases b with b|b <;> rcases want_slot f with g|g <;> counting
      · exact s
      · rcases b with b|b <;> rcases want_slot f with g|g <;> counting
    subst w
    obtain ⟨rfl,rfl⟩ := slot_unique a v c q
    exact f
  · exact fun f => ⟨i,l,j,a.trans_le (width_le n i),k,t.le,a,c,f⟩

theorem get (r : ∀ t, t < 4*n → (Sharp.Bit m.R u t ↔ rule n P t u))
    (l : i ≤ m.R.len n) (a : j < width n i) :
    ∃ k, (hi n u i j ↔ want n P u i j k (2*k)) ∧
      (carry n u i (j+1) ↔ want n P u i j k (2*k+1)) := by
  obtain ⟨k,g⟩ := diff (show j+1 ≤ 2*width n i by counting [nn j])
  have c : k+j+1=2*width n i := by counting
  have t : k ≤ 2*n := by counting [nn j,width_le n i]
  refine ⟨k, Iff.trans ?_ (read r l a c (.inl rfl)),
    Iff.trans ?_ (read r l a c (.inr rfl))⟩
  · refine ⟨?_,fun h => ⟨k,t,c,h⟩⟩
    rintro ⟨w,_,e,f⟩
    rwa [show w=k by counting] at f
  · refine ⟨?_,fun h => ⟨by counting [nn j],k,t,by counting,h⟩⟩
    rintro ⟨_,w,_,e,f⟩
    rwa [show w=k by counting] at f

theorem start (r : ∀ t, t < 4*n → (Sharp.Bit m.R u t ↔ rule n P t u))
    (a : j < n) : hi n u 0 j ↔ P j := by
  obtain ⟨k,e,_⟩ := get r (nn _) (show j < width n 0 by rwa [width_zero])
  rw [e]
  refine ⟨?_,fun p => .inl ⟨rfl,rfl,p⟩⟩
  rintro (⟨_,_,p⟩|⟨d,_,z,_⟩)
  · exact p
  · exfalso; counting [nn d]

theorem later (r : ∀ t, t < 4*n → (Sharp.Bit m.R u t ↔ rule n P t u))
    (l : i < m.R.len n) (a : j < width n (i+1)) :
    (hi n u (i+1) j ↔ firstBit n u i j) ∧
    (carry n u (i+1) (j+1) ↔ secondBit n u i j) := by
  obtain ⟨k,f,g⟩ := get r (step l) a
  rw [f,g]
  have z : i+1 ≠ 0 := (lt_of_le_of_lt (nn i) (lt_add_one _)).ne'
  have e : 2*k ≠ 2*k+1 := (lt_add_one _).ne
  simp [want,z,e,e.symm,l]

end Writer

theorem make_tape (h : m.Upper) (b : Small n) (p : m.Scan P) :
    ∃ u, Tape n P u := by
  have s : Small (4*n) := by simpa only [Nat.cast_ofNat] using b.scale 4
  obtain ⟨u,v,r⟩ := bitRec (f := Writer.rule n P) (Writer.ruleScan b p) h s
    (Writer.causal n P)
  refine ⟨u,v,fun _ => Writer.start r,?_⟩
  intro i l j a
  obtain ⟨f,g⟩ := Writer.later r l a
  rw [propext f,propext g]
  exact Writer.digit _ _ _ _

end
end Rank.PairScan
