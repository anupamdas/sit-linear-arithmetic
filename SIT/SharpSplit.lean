import SIT.SharpAdditivity

/-!
# Crowded halves in a small pigeonhole argument

All maps in this file are read off a fixed trace. In particular the count
tables are parameters to the induction, never existentially quantified tapes.
-/
namespace SIT.Sharp.Split
open FragBuss FragDef Semantics

variable {D : Type} {R : Ops D}

def hit (R : Ops D) (z : D) (J : D → D → Prop) (a b i : D) : Prop :=
  ∃ y, R.le y (R.len z) ∧ J i y ∧ R.le a y ∧ ¬R.le b y

structure Interval (R : Ops D) (J : D → D → Prop) (m k : D) : Prop where
  total : ∀ i, ¬R.le m i → ∃ y, ¬R.le k y ∧ J i y
  unique : ∀ {i y y'}, ¬R.le m i → ¬R.le k y → ¬R.le k y' → J i y → J i y' → y = y'

def Injective (R : Ops D) (J : D → D → Prop) (m : D) : Prop :=
  ∀ i j y, ¬R.le m i → ¬R.le m j → J i y → J j y → i = j

def middle (R : Ops D) (a b : D) := R.half (R.add a b)

def Agrees (R : Ops D) (m : D) (A B : D → D → Prop) : Prop :=
  ∀ s, R.le s m → ∀ c, A s c ↔ B s c

/-- Current intervals `E`, selected counts `C`, left and right counts
`L`, `U`. A round has requirements only for an ordered small interval.
The left half is selected exactly if its count exceeds its width. -/
structure Trace (R : Ops D) (z : D) (J : D → D → Prop) (m k : D)
    (E C L U : D → D → D → Prop) : Prop where
  start : E R.zero R.zero k
  initial : Agrees R m (fun s c => c = s) (C R.zero)
  step : ∀ {t a b}, ¬R.le (R.len (R.len z)) t → E t a b → R.le a b → R.le b k →
    let d := middle R a b
    PrefixLaw R m (hit R z J a d) (L t) ∧ PrefixLaw R m (hit R z J d b) (U t) ∧
    ∀ c, L t m c →
      (¬R.le (R.add a c) d ∧ E (R.succ t) a d ∧ Agrees R m (L t) (C (R.succ t))) ∨
      (R.le (R.add a c) d ∧ E (R.succ t) d b ∧ Agrees R m (U t) (C (R.succ t)))

section Arithmetic
variable (H : R.Models 0) {x y a b k : D}
include H

private theorem leftAdd (a b c : D) : R.le a b ↔ R.le (R.add c a) (R.add c b) := by
  rw [H.discrete.add_comm c a,H.discrete.add_comm c b]
  exact H.discrete.add_le _ _ _

private theorem halfBounds (h : R.le x (R.add y y)) :
    R.le (R.half x) y ∧ R.le x (R.add (R.half x) y) := by
  let d := H.discrete
  let q := R.half x
  have lo : R.le (R.add q q) x := by
    rcases (H.half_iff q x).mp rfl with e|e
    · rw [e]; exact d.refl _
    exact (d.le_iff _ _).mpr ⟨_,e⟩
  have u : R.le q y := by
    apply Classical.byContradiction
    intro bad
    exact bad ((leftAdd H _ _ y).mpr (d.trans
      ((d.add_le _ _ q).mp ((d.total _ _).resolve_right bad)) (d.trans lo h)))
  refine ⟨u,?_⟩
  by_cases v : R.le y q
  · have e := d.antisymm v u
    exact d.trans h ((d.add_le _ _ y).mp (by rw [e]; exact d.refl _))
  rcases (H.half_iff q x).mp rfl with e|e
  · exact d.trans (show R.le x (R.add q q) from e ▸ d.refl _) ((leftAdd H _ _ q).mp u)
  · have eq : R.add q (R.succ q) = x := (d.add_assoc ..).symm.trans e
    exact d.trans (show R.le x (R.add q (R.succ q)) from eq ▸ d.refl _)
      ((leftAdd H _ _ q).mp (d.discrete v))

private theorem middle_move (a w : D) : middle R a (R.add a w) = R.add a (R.half w) := by
  let d := H.discrete
  have dbl (x : D) : R.add (R.add a x) (R.add a x) = R.add a (R.add a (R.add x x)) := by
    rw [d.add_assoc,← d.add_assoc x,d.add_comm x a,d.add_assoc a x]
  apply Eq.symm
  apply (H.half_iff ..).mpr
  rw [dbl]
  rcases (H.half_iff _ w).mp rfl with e|e
  · exact Or.inl (by rw [e])
  · exact Or.inr (by unfold Functional.Ops.succ at e ⊢; rw [d.add_assoc,d.add_assoc,e])

theorem halves (order : R.le a b) (wide : R.le b (R.add a (R.succ k))) :
    R.le a (middle R a b) ∧ R.le (middle R a b) b ∧
    R.le (middle R a b) (R.add a (R.succ (R.half k))) ∧
    R.le b (R.add (middle R a b) (R.succ (R.half k))) := by
  let d := H.discrete
  obtain ⟨w,rfl⟩ := (d.le_iff _ _).mp order
  have e (q : D) : R.add (R.succ q) (R.succ q) = R.succ (R.succ (R.add q q)) := by
    unfold Functional.Ops.succ
    rw [d.add_assoc,d.add_comm R.one (R.add q R.one)]
    simp only [d.add_assoc]
  have upper : R.le (R.succ k) (R.add (R.succ (R.half k)) (R.succ (R.half k))) := by
    rw [e]
    apply (d.add_le _ _ R.one).mp
    rcases (H.half_iff _ k).mp rfl with h|h
    · rw [h]; exact (d.le_iff ..).mpr ⟨_,rfl⟩
    · rw [h]; exact d.refl _
  have hw : R.le (R.half w) w :=
    (halfBounds H ((d.le_iff _ _).mpr ⟨_,rfl⟩)).1
  obtain ⟨u,v⟩ := halfBounds H (d.trans ((leftAdd H ..).mpr wide) upper)
  rw [middle_move H,d.add_assoc]
  exact ⟨(d.le_iff _ _).mpr ⟨_,rfl⟩,(leftAdd H ..).mp hw,
    (leftAdd H ..).mp u,(leftAdd H ..).mp v⟩

theorem cover {z : D} {J : D → D → Prop} {i d : D} (ad : R.le a d) (db : R.le d b) :
    hit R z J a b i ↔ hit R z J a d i ∨ hit R z J d b i := by
  constructor
  · rintro ⟨y,l,j,ylo,yhi⟩
    by_cases h : R.le d y
    · exact .inr ⟨y,l,j,h,yhi⟩
    · exact .inl ⟨y,l,j,ylo,h⟩
  · rintro (⟨y,l,j,ylo,yhi⟩|⟨y,l,j,ylo,yhi⟩)
    · exact ⟨y,l,j,ylo,fun h => yhi (H.discrete.trans db h)⟩
    · exact ⟨y,l,j,H.discrete.trans ad ylo,yhi⟩

theorem disjoint {z m : D} {J : D → D → Prop} {i d : D}
    (f : Interval R J m k) (db : R.le d b) (bk : R.le b k) (lt : ¬R.le m i) :
    hit R z J a d i → ¬hit R z J d b i := by
  rintro ⟨y,_,j,_,hi⟩ ⟨w,_,j',lo,hi'⟩
  have eq := f.unique lt (fun v => hi (H.discrete.trans db (H.discrete.trans bk v)))
    (fun v => hi' (H.discrete.trans bk v)) j j'
  exact hi (eq.symm ▸ lo)
end Arithmetic
end SIT.Sharp.Split
