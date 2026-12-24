import Rank.Chunks
import Rank.RowRead

/-!
# Access across temporary word boundaries
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {j x y w : m.X} {t : ℕ → m.X}

open Blocks.Plain

theorem Setup.totalAt (s : Setup r) : r.atTotal t j x ↔
    j*m.R.len r.group + m.R.len r.group ≤ 32*r.ell ∧ m.R.len x ≤ m.R.len r.group ∧
    ∀ k, k < m.R.len r.group →
      (r.tupleBit t (j*m.R.len r.group+k) ↔ Sharp.Bit m.R x k) := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.atTotal,before ((lle_self _).trans s.groom)]

theorem Setup.total_unique (s : Setup r)
    (a : r.atTotal t j x) (b : r.atTotal t j y) : x = y := by
  obtain ⟨_,c,d⟩ := s.totalAt.mp a
  obtain ⟨_,g,h⟩ := s.totalAt.mp b
  exact bit_ext c g (length_small _) (fun k l => (d k l).symm.trans (h k l))

theorem Setup.total_from (s : Setup r)
    (e : ∀ i, i < 32*r.ell → (r.tupleBit t i ↔ Sharp.Bit m.R w i))
    (l : j*r.h < r.group) (v : Slice w (j*m.R.len r.group) (m.R.len r.group) x) :
    r.atTotal t j x := by
  have g := s.chunks_fit l
  exact s.totalAt.mpr ⟨g,v.1,fun k b => (e _ (by counting)).trans (v.2 _ b)⟩

theorem Local.tupleBit (r : m.Page) (t : ℕ → m.X) {A : Type} [Variables m A]
    {i : A → m.X} (hi : m.Local i) : m.Scan (fun x => r.tupleBit t (i x)) := by
  have e := hi.lift (B := m.X)
  read_all [Region.tupleBit]
  apply Scan.any
  intro j _
  scanning

theorem Local.atTotal (r : m.Page) (t : ℕ → m.X) {A : Type} [Variables m A]
    {i x : A → m.X} (hi : m.Local i) (hx : m.Local x) :
    m.Scan (fun y => r.atTotal t (i y) (x y)) := by
  have i' := hi.lift (B := m.X)
  have x' := hx.lift (B := m.X)
  read_all [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.atTotal]
  apply Scan.and (by scanning)
  apply Scan.and (by scanning)
  apply Local.all (Local.fixed _)
  apply Scan.imp (by scanning)
  apply Scan.iff
  · apply Local.tupleBit; scanning
  · scanning

theorem Setup.previous (s : Setup r) (l : j ≤ r.group) :
    r.previous t j x ↔ (j = 0 ∧ x = 0) ∨ ∃ i, i < j ∧ i+1 = j ∧ r.atTotal t i x := by
  read_terms [Region.previous,inside (l.trans s.groom)]

theorem Setup.prev_zero (s : Setup r) : r.previous t 0 x ↔ x = 0 := by
  rw [s.previous (nn _)]
  exact ⟨by rintro (⟨_,p⟩|⟨i,g,_⟩); exact p; exact (g (nn i)).elim,fun g => .inl ⟨rfl,g⟩⟩

theorem Setup.prev_succ (s : Setup r) (l : j < r.group) :
    r.previous t (j+1) x ↔ r.atTotal t j x := by
  rw [s.previous (step l)]
  refine ⟨?_,fun g => .inr ⟨j,lt_add_one _,rfl,g⟩⟩
  rintro (⟨e,_⟩|⟨i,g,h,p⟩)
  · exact (m.disc.succ_ne_zero j e).elim
  · rw [← add_right_cancel h]
    exact p

theorem Local.previous (r : m.Page) (t : ℕ → m.X) {A : Type} [Variables m A]
    {i x : A → m.X} (hi : m.Local i) (hx : m.Local x) :
    m.Scan (fun y => r.previous t (i y) (x y)) := by
  have i' := hi.lift (B := m.X)
  have x' := hx.lift (B := m.X)
  read_all [Region.previous]
  apply Scan.or (by scanning)
  apply Local.ex (Local.fixed _)
  apply Scan.and (by scanning)
  apply Scan.and (by scanning)
  apply Local.atTotal <;> scanning


end
end Rank.Engine

