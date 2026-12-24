import SIT.SharpPadded

/-!
# Advancing the proof boundary through one reserved slot

Slot specifications use the uncompressed event positions. Their
conclusions identify the corresponding literal output prefix.
-/
namespace SIT.Sharp.Padded
variable {m : World} {n i j : m.D} {keep : m.D → Prop}
    {tok C : m.D → m.D → Prop} {u v q : m.R.Word}

def Slot (m : World) (n : m.D) (keep : m.D → Prop) (tok : m.D → m.D → Prop)
    (i j : m.D) (v : m.R.Word) :=
  m.O.le (m.O.add i (m.h.size v)) j ∧ m.O.le j n ∧
    (∀ k, m.R.LT k (m.h.size v) → keep (m.O.add i k)) ∧
    (∀ k d, m.R.LT k (m.h.size v) → Digit m v.raw k d → tok (m.O.add i k) d) ∧
    (∀ k, m.O.le (m.O.add i (m.h.size v)) k → m.R.LT k j → ¬ keep k)

theorem Slot.advance (h : Slot m n keep tok i j v) (c : Compacted m n keep tok C q)
    (pref : Pref u q) (st : C i (m.h.size u)) :
    Pref (u ⋄ v) q ∧ C j (m.h.size (u ⋄ v)) := by
  obtain ⟨room,last,all,print,none⟩ := h
  obtain ⟨⟨p,t,eq,sz⟩,endp⟩ := c.slot st room last all print none
  obtain ⟨w,hw⟩ := pref
  have e := (FragWord.Word.same_cut m.ind (eq.symm.trans hw) ((size_eq p u).mp sz)).1
  subst p
  refine ⟨⟨t,eq.trans (m.stream.assoc ..).symm⟩,?_⟩
  rwa [size_cat,m.h.add_eq]

theorem Slot.gap (h : Slot m n keep tok i j m.stream.empty)
    (c : Compacted m n keep tok C q) (st : C i (m.h.size u)) : C j (m.h.size u) := by
  obtain ⟨room,last,_,_,none⟩ := h
  rw [size_empty,m.h.emb_zero,m.h.discrete.add_zero] at room none
  exact c.gap st room last none

end SIT.Sharp.Padded
