import Rank.Spacing

/-!
# Cantor addresses fit in the chosen bit area
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {x y u v : m.X}


def tri (x : m.X) := m.R.half (x*(x+1))

theorem twice (s : m.X) : 2*tri s = s*(s+1) := by
  unfold tri
  have hh (x : m.X) : m.R.half (2*x) = x := by
    symm
    exact (m.basic.half_iff _ _).mpr (.inl (two_mul _).symm)
  obtain a|a := shift_eq s 0
  · rw [msp0] at a
    rw [a,mul_assoc,hh]
  · rw [msp0] at a
    let k := m.R.msp s (0+1)
    have e : s+1 = 2*(k+1) := by unfold k; counting
    rw [e,mul_left_comm s 2,hh]

theorem tri_strict (e : x < y) : tri x + x < tri y := by
  have g := mul_le_mul (step e) (show x+1+1 ≤ y+1 by counting) (nn _) (nn _)
  counting [twice x,twice y]

theorem cantor_eq (x y : m.X) : m.lang.cantor x y = tri (x+y)+y := rfl
theorem twice_cantor (x y : m.X) :
    2*m.lang.cantor x y = (x+y)*(x+y+1)+2*y := by
  rw [cantor_eq,mul_add,twice]
theorem cantor_lt (e : x+y < u+v) : m.lang.cantor x y < m.lang.cantor u v := by
  rw [cantor_eq,cantor_eq]
  have t := tri_strict e
  counting [nn x,nn v]

theorem unpair (a : m.lang.cantor x y = m.lang.cantor u v) : x = u ∧ y = v := by
  rcases lt_trichotomy (x+y) (u+v) with h|h|h
  · exact (cantor_lt h a.ge).elim
  · rw [cantor_eq,cantor_eq,h] at a
    exact ⟨by counting,by counting⟩
  · exact (cantor_lt h a.le).elim

theorem cantor_mono (x : m.X) (e : y ≤ v) :
    m.lang.cantor x y ≤ m.lang.cantor x v := by
  rcases e.eq_or_lt with rfl|l
  · exact le_rfl
  · exact (cantor_lt (add_lt_add_left l x)).le

theorem cantor_lower (x : m.X) (a : 16 ≤ y) : x+152 ≤ m.lang.cantor x y := by
  have e := twice_cantor x y
  have l := mul_le_mul (show x+16 ≤ x+y by counting) (show 17 ≤ x+y+1 by counting [nn x])
    (by norm_num) (nn _)
  counting [nn x]

theorem cantor_larger (x : m.X) (a : y ≤ 30) :
    m.lang.cantor x y + 32 ≤ (x+32)*(x+32) := by
  have l := mul_le_mul (show x+y ≤ x+30 by counting) (show x+y+1 ≤ x+31 by counting)
    (nn _) (nn _)
  counting [twice_cantor x y,nn x,nn (x*x)]

theorem address_larger (a : 4*y ≤ x) :
    m.lang.cantor x y + 1 ≤ (x+32)*(x+32) := by
  have l := mul_le_mul (show 4*(x+y) ≤ 5*x by counting) (show 4*(x+y+1) ≤ 5*x+4 by counting)
    (nn _) (nn _)
  counting [twice_cantor x y,nn x,nn (x*x)]

theorem Local.cantor {A : Type} [Variables m A] {i j : A → m.X} (a : m.Local i)
    (b : m.Local j) : m.Local fun x => m.lang.cantor (i x) (j x) := by
  simp only [cantor_eq,tri]
  scanning

theorem Setup.address_space (s : Setup r) (q : 1 < r.h)
    (e : m.lang.boundary r.h v) (l : m.R.len (x+32) ≤ 6*(v+1))
    (h : 152*r.h ≤ x) :
    r.localWidth*(m.lang.cantor x r.h+1) ≤ r.m := by
  have t : 4*r.h ≤ x := by counting [nn r.h]
  have b := (lmono (address_larger t)).trans (lprod (x+32) (x+32))
  have w := lle_self r.localWidth
  rw [localWidth] at w
  have d := lle_self (3*r.h+1)
  apply le_of_lt
  apply lreflect
  apply lt_of_le_of_lt (lprod ..)
  rw [← ell r,localWidth]
  counting [edge_16 e (s.hlarge q),edge_lower e,nn v]


end
end Rank.Engine

