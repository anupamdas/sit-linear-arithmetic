import SIT.SharpPrint
import SIT.SharpSlotLetters

/-!
# Word intervals on a padded tape

A cell below 16 is a four-bit digit. Any larger cell is padding.
The input and output tapes remain distinct. The following tests work on
arbitrary tapes, including prefixes without a valid description.
-/
namespace SIT.Sharp
open FragDef Semantics
variable {m : World}

structure CellWord (m : World) (Z u N w p width : m.D) (v : m.R.Word) : Prop where
  small : m.O.le width (m.O.len Z)
  fits : m.O.le (m.h.size v) width
  letters : ∀ i d, m.R.LT i (m.h.size v) → Digit m v.raw i d →
    Cell m.O Z u N w (m.O.add p i) d
  padding : ∀ i, m.O.le (m.h.size v) i → m.R.LT i width →
    ∃ d, Cell m.O Z u N w (m.O.add p i) d ∧ m.O.le (m.R.emb 16) d

namespace CellWord
variable {Z u N w w' p width n i d j : m.D} {v v' : m.R.Word}

theorem letter (h : CellWord m Z u N w p width v) (hi : m.R.LT i (m.h.size v)) :
    Cell m.O Z u N w (m.O.add p i) d ↔ Digit m v.raw i d := by
  refine ⟨fun e => ?_,h.letters i d hi⟩
  obtain ⟨c,f,_⟩ := digit_exists m v.raw i
  exact Cell.unique m.h (h.letters i c hi f) e ▸ f

theorem size_le (h : CellWord m Z u N w p width v) (g : CellWord m Z u N w p width v') :
    m.O.le (m.h.size v) (m.h.size v') := by
  apply Classical.byContradiction
  intro lt
  obtain ⟨d,w,le⟩ := g.padding _ (m.R.refl _) (m.R.lt_of_lt_of_le lt h.fits)
  exact ((h.letter lt).mp w).small le

theorem unique (h : CellWord m Z u N w p width v) (g : CellWord m Z u N w p width v') :
    v = v' := by
  have eq := m.R.antisymm (h.size_le g) (g.size_le h)
  apply digit_ext eq
  intro i lt d u
  exact (g.letter (eq ▸ lt)).mp (h.letters i d lt u)

theorem transfer (h : CellWord m Z u N w p width v)
    (same : ∀ i d, m.R.LT i width →
      (Cell m.O Z u N w (m.O.add p i) d ↔ Cell m.O Z u N w' (m.O.add p i) d)) :
    CellWord m Z u N w' p width v := by
  refine ⟨h.small,h.fits,fun i d lt digit =>
    (same i d (m.R.lt_of_lt_of_le lt h.fits)).mp (h.letters _ _ lt digit),?_⟩
  intro i lo hi
  obtain ⟨d,w,le⟩ := h.padding i lo hi
  exact ⟨d,(same i d hi).mp w,le⟩

theorem transfer_prefix (h : CellWord m Z u N w p width v)
    (same : ∀ i d, m.R.LT i (m.O.add p width) →
      (Cell m.O Z u N w i d ↔ Cell m.O Z u N w' i d)) :
    CellWord m Z u N w' p width v := by
  apply h.transfer
  intro i d lt
  apply same
  rw [← m.h.add_eq,← m.h.add_eq]
  exact (m.R.add_lt_left ..).mpr lt

def Shape (m : World) (Z u N w p width n : m.D) : Prop :=
  m.O.le width (m.O.len Z) ∧ m.O.le n width ∧
    ∀ i, m.O.le i (m.O.len Z) → m.R.LT i width →
      ∃ d, m.O.le d (m.O.len Z) ∧ Cell m.O Z u N w (m.O.add p i) d ∧
        (m.R.LT i n ↔ m.R.LT d (m.R.emb 16))

theorem shape (h : CellWord m Z u N w p width v) :
    Shape m Z u N w p width (m.h.size v) := by
  refine ⟨h.small,h.fits,?_⟩
  intro i _ hi
  by_cases le : m.O.le (m.h.size v) i
  · obtain ⟨d,e,b⟩ := h.padding _ le hi
    exact ⟨_,e.1,e,iff_of_false (fun e => e le) (fun e => e b)⟩
  · obtain ⟨d,e,b⟩ := digit_exists m v.raw i
    have f := h.letters _ _ le e
    exact ⟨_,f.1,f,iff_of_true le b⟩

theorem Shape.exists_word (h : Shape m Z u N w p width n) :
    ∃ v, CellWord m Z u N w p width v ∧ m.h.size v = n := by
  let A := base m.D
  let Δ := A.push.push.push.push.push.push
  let x : Δ.X := (((((((),Z),u),N),w),p),n)
  let F := fun (y : Δ.X) i d => Cell m.O y.1.1.1.1.1.2 y.1.1.1.1.2 y.1.1.1.2 y.1.1.2
    (m.O.add y.1.2 i) d
  have start : A.sat (fun _ => m.O.zero) () := trivial
  have sat := Ctx.assign (Ctx.assign (Ctx.assign (Ctx.assign (Ctx.assign (Ctx.assign
    start Z) u) N) w) p) n
  let e1 := A.push.push.push.push.push.ext
  let e2 := A.push.push.push.push.ext.comp e1
  let e3 := A.push.push.push.ext.comp e2
  let e4 := A.push.push.ext.comp e3
  let e5 := A.push.ext.comp e4
  have hz := (Num.last m.O A).lift e5
  have df : RuleDef m.O Δ F := by
    intro Θ r e i d hi hd
    exact Cell.definable (hz.lift e) ((Num.last m.O A.push).lift (e4.comp e))
      ((Num.last m.O A.push.push).lift (e3.comp e))
      ((Num.last m.O A.push.push.push).lift (e2.comp e))
      (((Num.last m.O A.push.push.push.push).lift (e1.comp e)).add hi) hd
  obtain ⟨v,len,read⟩ := printDigits (m := m) (Γ := Δ) (x := x) (F := F)
    sat hz (Num.last m.O A.push.push.push.push.push) df (m.R.trans h.2.1 h.1)
    (fun _ _ _ _ _ f _ g => Cell.unique m.h g f)
  refine ⟨v,⟨h.1,by rw [len]; exact h.2.1,?_,?_⟩,len⟩
  · intro i d lt dig
    rw [len] at lt
    have iw := m.R.lt_of_lt_of_le lt h.2.1
    obtain ⟨c,_,cell,good⟩ := h.2.2 i (m.R.trans (m.R.le_of_lt iw) h.1) iw
    exact (read i c lt (good.mp lt) cell).unique dig ▸ cell
  · intro i lo hi
    rw [len] at lo
    obtain ⟨c,_,cell,good⟩ := h.2.2 i (m.R.trans (m.R.le_of_lt hi) h.1) hi
    exact ⟨_,cell,Classical.byContradiction fun bad => good.mpr bad lo⟩

end CellWord
end SIT.Sharp
