import Rank.Bounded
import Rank.Divisions

/-!
# Truncated differences and integer division in the ambient arithmetic
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {f g : A → m.X} {P Q : A → Prop} {k n l x y z i j : m.X}


open Classical in
def cutSub (x y : m.X) : m.X :=
  if h : y ≤ x then Classical.choose (diff h) else 0

theorem cutSub_of_le (h : y ≤ x) : y+cutSub x y = x := by
  rw [cutSub,dif_pos h]
  exact Classical.choose_spec (diff h)
theorem cutSub_of_lt (h : x < y) : cutSub x y = 0 := by
  rw [cutSub,dif_neg (not_le.mpr h)]

theorem cutSub_spec (x y z : m.X) :
    cutSub x y=z ↔ (y+z=x ∨ x<y ∧ z=0) := by
  rcases le_or_gt y x with e|e
  · rw [or_iff_left (fun h => (not_lt_of_ge e) h.1),← cutSub_of_le e]
    have d : cutSub (y+cutSub x y) y = cutSub x y :=
      add_left_cancel (cutSub_of_le le_self_add)
    rw [d,add_right_inj,eq_comm]
  · rw [cutSub_of_lt e,or_iff_right (fun h : y+z=x => e (le_self_add.trans h.le)),
      and_iff_right e,eq_comm]

theorem cutSub_le (x y : m.X) : cutSub x y ≤ x := by
  rcases le_or_gt y x with e|e
  · exact le_add_self.trans (cutSub_of_le e).le
  rw [cutSub_of_lt e]; exact nn _

variable [Wide m]

theorem Dfn.cutSub (h : m.Dfn f) (j : m.Dfn g) :
    m.Dfn (fun a => Engine.cutSub (f a) (g a)) := by
  apply Dfn.of_graph
  · intro b; obtain ⟨v,e⟩ := h.estimate b
    exact ⟨v,fun x c => (cutSub_le ..).trans (e x c)⟩
  simp only [cutSub_spec]
  elem_arith

def divSpec (x y z : m.X) := y = 0 ∧ z = 0 ∨ z*y ≤ x ∧ x < (z+1)*y

theorem div_exists (x y : m.X) : ∃ z, divSpec x y z := by
  rcases (nn y).eq_or_lt with e|e
  · exact ⟨0,Or.inl ⟨e.symm,rfl⟩⟩
  obtain ⟨_,⟨z,rfl⟩,l,u⟩ := floor_exists (short x) e
  exact ⟨z,Or.inr ⟨l,by rwa [add_mul,one_mul]⟩⟩

def quot (x y : m.X) := (div_exists x y).choose

theorem quot_bound (x : m.X) (h : 0 < y) : quot x y*y ≤ x ∧ x < (quot x y+1)*y :=
  (div_exists x y).choose_spec.resolve_left (fun a => h.ne' a.1)

theorem quot_spec (x y z : m.X) : quot x y=z ↔ divSpec x y z := by
  constructor
  · rintro rfl; exact (div_exists _ _).choose_spec
  intro g
  rcases (nn y).eq_or_lt with e|e
  · have a := (div_exists x y).choose_spec
    rw [← e] at a g ⊢
    simp [divSpec,not_lt.mpr (nn x)] at a g
    exact a.trans g.symm
  obtain ⟨l,u⟩ := quot_bound x e
  obtain ⟨r,t⟩ := g.resolve_left (fun a => e.ne' a.1)
  rcases lt_trichotomy (quot x y) z with b|b|b
  · exact (u ((mul_le_mul_of_nonneg_right (step b) (nn _)).trans r)).elim
  · exact b
  exact (t ((mul_le_mul_of_nonneg_right (step b) (nn _)).trans l)).elim

theorem quot_le (x y : m.X) : quot x y ≤ x := by
  rcases (nn y).eq_or_lt with e|e
  · rw [(quot_spec _ _ _).mpr (Or.inl ⟨e.symm,rfl⟩)]; exact nn _
  exact (k_le e _).trans (quot_bound x e).1

theorem Dfn.quot (h : m.Dfn f) (j : m.Dfn g) :
    m.Dfn (fun a => Engine.quot (f a) (g a)) := by
  apply Dfn.of_graph
  · intro b; obtain ⟨v,e⟩ := h.estimate b
    exact ⟨v,fun x c => (quot_le ..).trans (e x c)⟩
  simp only [quot_spec,divSpec]
  elem_arith


end
end Rank.Engine

