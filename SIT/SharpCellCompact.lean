import SIT.SharpPadded
import SIT.SharpCellRead
import SIT.SharpSlotInd

/-!
# Recovering ordinary words from the second tape

Digits below 16 are copied to the compacted word. A slot consisting of
one word followed by padding becomes a literal slice at its ranked start.
No other positions of the tape have to be well-formed slots for this result.
-/
namespace SIT.Sharp
open FragDef Semantics
variable {m : World} {Γ : Ctx m.D} {σ : Val m.D} {x : Γ.X}
  {Z u N w p width s : m.D} {q v : m.R.Word} {C : m.D → m.D → Prop}

def Retained (m : World) (Z u N w i : m.D) :=
  ∃ d, m.O.le d (m.O.len Z) ∧ m.R.LT d (m.R.emb 16) ∧ Cell m.O Z u N w i d

theorem Retained.defn {Z u N w : Fn Γ}
    (hZ : Num m.O Γ Z) (hu : Num m.O Γ u) (hN : Num m.O Γ N) (hw : Num m.O Γ w) :
    TestDef m.O Γ (fun y => Retained m (Z y) (u y) (N y) (w y)) := by
  intro Δ _ e i hi
  unfold Retained
  apply (hZ.lift e).sharpEx
  intro Θ _ g d hd
  let f := e.comp g
  exact ((Num.emb m.h Θ 16).leS hd).neg.and
    (Cell.definable (hZ.lift f) (hu.lift f) (hN.lift f) (hw.lift f) (hi.lift g) hd)

abbrev CellCompact (m : World) (Z u N w : m.D) :=
  Compacted m N (Retained m Z u N w) (Cell m.O Z u N w)

theorem withCellCompacted {Z u N w : Fn Γ} (hx : Γ.sat σ x)
    (hZ : Num m.O Γ Z) (hu : Num m.O Γ u) (hN : Num m.O Γ N) (hw : Num m.O Γ w)
    (small : m.O.le (N x) (m.O.len (Z x))) (nz : m.O.len (Z x) ≠ m.O.zero) {Q : Prop}
    (k : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {τ : Val m.D} {y : Δ.X}, Δ.sat τ y → r y = x →
      ∀ q C, WNum m.h Δ (fun _ => q) → RuleDef m.O Δ (fun _ => C) →
        CellCompact m (Z x) (u x) (N x) (w x) C q → Q) : Q := by
  refine withCompacted (m := m) (P := fun y => Retained m (Z y) (u y) (N y) (w y))
    (F := fun y => Cell m.O (Z y) (u y) (N y) (w y)) hx hZ hN
    (Retained.defn (m := m) hZ hu hN hw) ?_ small nz ?_ k
  · intro Δ _ g i d hi hd
    exact Cell.definable (hZ.lift g) (hu.lift g) (hN.lift g) (hw.lift g) hi hd
  · rintro i _ ⟨d,_,bd,here⟩
    exact ⟨d,bd,here,fun _ _ there => there.unique m.h here⟩

theorem Compacted.cellWord (c : CellCompact m Z u N w C q)
    (start : C p s) (bound : m.O.le (m.O.add p width) N)
    (word : CellWord m Z u N w p width v) :
    Slice q s v ∧ C (m.O.add p width) (m.O.add s (m.h.size v)) := by
  refine c.slot start (add_l m.h p word.fits) bound ?_ word.letters ?_
  · intro k lt
    obtain ⟨d,read,bd⟩ := digit_exists m v.raw k
    have letter := word.letters k d lt read
    exact ⟨d,letter.1,bd,letter⟩
  · rintro k lo hi ⟨d,_,bd,read⟩
    let h := m.h.discrete
    obtain ⟨i,rfl⟩ := (h.le_iff ..).mp (h.trans (le_add m.h _ _) lo)
    rw [h.add_comm p (m.h.size v),h.add_comm p i] at lo
    have up : m.R.LT i width := fun bad => hi (add_l m.h p bad)
    obtain ⟨e,here,big⟩ := word.padding i ((h.add_le ..).mpr lo) up
    exact bd (here.unique m.h read ▸ big)

namespace Queue
variable {z sep n c a i t : m.D} {K W : Test m.D} {L : Letters m.D} {F : Entry m.D}

/-- One literal word followed by the private padding digit 16. -/
def Spells (m : World) (width : m.D) (f : m.D → m.D → Prop) (v : m.R.Word) :=
  m.O.le (m.h.size v) width ∧
    ∀ k d, m.R.LT k width → (f k d ↔
      (m.R.LT k (m.h.size v) ∧ Digit m v.raw k d) ∨
      (m.O.le (m.h.size v) k ∧ d = m.R.emb 16))

theorem Described.entry
    (tape : Described m.O z sep n K L W Z u c F w)
    (small : m.O.le (m.O.mul c (m.O.succ n)) (m.O.len Z))
    (pad : m.O.le (m.R.emb 16) (m.O.len Z))
    (fits : m.O.le (m.O.len (m.R.emb 16)) (m.O.len u))
    (slot : Slot m.O z sep n K L W i a p t)
    (emit : Spells m (m.O.mul c (m.O.succ a)) (F i a w) v) :
    CellWord m Z u (m.O.mul c (m.O.succ n)) w (m.O.mul c p)
      (m.O.mul c (m.O.succ a)) v := by
  let h := m.h.discrete
  have bound := h.trans (slot.bound m.h c) small
  rw [← slot.length m.h,h.add_comm] at bound
  refine ⟨h.trans (le_add m.h _ _) bound,emit.1,?_,?_⟩
  · intro k d lt read
    have bd := m.R.le_of_lt read.small
    have active := m.R.lt_of_lt_of_le lt emit.1
    apply tape.forces slot active (h.trans bd pad) (h.trans (m.h.len_mono bd) fits)
      ((emit.2 k d active).mpr (Or.inl ⟨lt,read⟩))
    intro e tr
    exact ((emit.2 k e active).mp tr).elim (fun r => r.2.unique read)
      (fun r => False.elim (lt r.1))
  · intro k le lt
    refine ⟨_,tape.forces slot lt pad fits
      ((emit.2 k _ lt).mpr (Or.inr ⟨le,rfl⟩)) ?_,h.refl _⟩
    intro e tr
    exact ((emit.2 k e lt).mp tr).elim (fun r => False.elim (r.1 le)) And.right

theorem Slot.compact (slot : Slot m.O z sep n K L W i a p t)
    (data : CellCompact m Z u (m.O.mul c (m.O.succ n)) w C q)
    (word : CellWord m Z u (m.O.mul c (m.O.succ n)) w (m.O.mul c p)
      (m.O.mul c (m.O.succ a)) v) :
    ∃ s, C (m.O.mul c p) s ∧ Slice q s v ∧ C (m.O.mul c (m.O.succ t)) (m.O.add s (m.h.size v)) := by
  have endp := slot.bound m.h c
  rw [← slot.length m.h] at endp
  obtain ⟨s,start⟩ := data.rank.total _ (m.h.discrete.trans (le_add m.h _ _) endp)
  obtain ⟨read,finish⟩ := data.cellWord start endp word
  rw [slot.length m.h] at finish
  exact ⟨s,start,read,finish⟩

end Queue
end SIT.Sharp
