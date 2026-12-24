import Rank.ShiftQueries

/-!
# Absolute token positions carried through a literal copy
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

def atOffset (a : m.X) (s : m.Pos) : m.Pos := ⟨a+s.start,a+s.stop⟩
theorem atOffset_tail (a : m.X) (s : m.Pos) :
    (atOffset a s).tail = atOffset a s.tail := by
  simp only [Span.tail,atOffset,lsucc,add_assoc]

theorem offset_live (a : m.X) (s : m.Pos) :
    (atOffset a s).nonempty ↔ s.nonempty := by
  read_terms [Span.nonempty,atOffset,add_lt_add_iff_left]

theorem offset_size (a : m.X) (s : m.Pos) (i : m.X) :
    (atOffset a s).size i ↔ s.size i := by
  read_terms [Span.size,atOffset,add_assoc,add_right_inj]

theorem offset_width (a : m.X) (s l : m.Pos) :
    (atOffset a s).eqSize (atOffset a l) ↔ s.eqSize l := by
  read_terms [Span.eqSize,atOffset]
  constructor <;> intro e <;> counting

structure Copy (p q a n : m.X) : Prop where
  lo : n ≤ m.R.len p
  hi : a+n ≤ m.R.len q
  legal : ∀ i, i < n → ∃ d, m.lang.nibble p i d
  digits : ∀ i, i < n → ∀ d, m.lang.nibble p i d ↔ m.lang.nibble q (a+i) d

namespace Copy
variable (v' : Copy p q a n)
include v'


theorem token (b : i < n) (δ : Tok) :
    m.lang.token q (a+i) δ ↔ m.lang.token p i δ := by
  rw [Print.token,Print.token,v'.digits i b]

theorem same (b : i < n) (g : j < n) :
    m.lang.sameDigit q (a+i) q (a+j) ↔ m.lang.sameDigit p i p j := by
  obtain ⟨_,t⟩ := v'.legal _ b
  obtain ⟨_,u⟩ := v'.legal _ g
  rw [Print.same_iff t u,Print.same_iff ((v'.digits _ b _).mp t) ((v'.digits _ g _).mp u)]

theorem between (b : j ≤ n) {F H : m.X → Prop}
    (g : ∀ k, i ≤ k → k ≤ j → (H (a+k) ↔ F k)) :
    m.lang.between q (a+i) (a+j) H ↔ m.lang.between p i j F := by
  rw [betweenL,betweenL]
  constructor
  · rintro ⟨k,_,l,r,e⟩
    obtain ⟨t,rfl⟩ := diff (le_self_add.trans r)
    have z := (add_le_add_iff_left _).mp l
    exact ⟨t,z.trans (b.trans v'.lo),z,by counting,(g _ (by counting) z).mp e⟩
  · rintro ⟨t,_,l,r,e⟩
    exact ⟨a+t,by counting [v'.hi],by counting,by counting,(g _ r l).mpr e⟩

theorem window (b : j ≤ n) {F H : m.X → Prop}
    (g : ∀ k, i ≤ k → k < j → (H (a+k) ↔ F k)) :
    m.lang.window q (a+i) (a+j) H ↔ m.lang.window p i j F := by
  rw [windowL,windowL]
  constructor
  · intro e k _ l r
    exact (g _ r l).mp (e _ (by counting [v'.hi]) (by counting) (by counting))
  · intro e k _ l r
    obtain ⟨t,rfl⟩ := diff (le_self_add.trans r)
    have z := (add_lt_add_iff_left _).mp l
    exact (g _ (by counting) z).mpr (e t (z.le.trans (b.trans v'.lo)) z (by counting))

theorem split (b : s.stop ≤ n) {F H : m.Pos → m.Pos → Prop}
    (g : ∀ k, s.start ≤ k → k ≤ s.stop →
      (H (atOffset a ⟨s.start,k⟩) (atOffset a ⟨k,s.stop⟩) ↔ F ⟨s.start,k⟩ ⟨k,s.stop⟩)) :
    (atOffset a s).split q H ↔ s.split p F :=
  v'.between b (i := s.start) (F := fun k => F ⟨s.start,k⟩ ⟨k,s.stop⟩)
    (H := fun k => H ⟨a+s.start,k⟩ ⟨k,a+s.stop⟩) g

theorem part (b : s.stop ≤ n) {F H : m.Pos → Prop}
    (g : ∀ v, s.start ≤ v.start → v.start ≤ v.stop → v.stop ≤ s.stop →
      (H (atOffset a v) ↔ F v)) :
    (atOffset a s).part q H ↔ s.part p F := by
  unfold Span.part atOffset
  dsimp only
  exact v'.between b fun i x _ => v'.between b fun j y z => g ⟨i,j⟩ x y z


end Copy


end
end Rank.Engine

