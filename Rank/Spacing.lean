import Rank.Setup

/-!
# Storage estimates at the actual group, piece and bit widths
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {v x j : m.X}


theorem shifted {j v : m.X} (h : m.lang.boundary j v) (i : ℕ) :
    ∃ y, m.lang.boundary (j+(i:m.X)) y ∧ y+1 = (2:m.X)^i*(v+1) := by
  induction i with
  | zero => exact ⟨v,by simpa using h,by simp⟩
  | succ i ih =>
    obtain ⟨x,a,c⟩ := ih
    refine ⟨x+x+1,?_,?_⟩
    · rw [Nat.cast_succ,← add_assoc]
      exact edge_double a
    rw [pow_succ',mul_assoc,← c]
    ring

theorem edge_16 {j v : m.X} (h : m.lang.boundary j v) (l : j+5 = m.R.len x) :
    16*(v+1) ≤ x := by
  obtain ⟨u,e,g⟩ := shifted h 4
  norm_num at e g
  rw [← g]
  exact step (lreflect (by rw [((edge ..).mp e).1,← l]; counting))

theorem edge_32 {j v : m.X} (h : m.lang.boundary j v) (l : m.R.len x ≤ j+5) :
    x < 32*(v+1) := by
  obtain ⟨u,e,g⟩ := shifted h 5
  norm_num at e g
  rw [← g]
  exact next_iff.mpr (edge_le e l)

namespace Setup

theorem small_ell (r : m.Page) : Small r.ell := length_small _
theorem small_h (s : Setup r) : Small r.h := s.small.mono s.hm
theorem small_g (s : Setup r) : Small r.group := (length_small _).mono s.groom
theorem small_p (s : Setup r) : Small r.page := (length_small _).mono s.proom
theorem two (s : Setup r) : 2 ≤ r.ell := by
  have k := lmono s.size
  rw [show (3:m.X) = 2*1+1 by norm_num,ldouble1,lone] at k
  rw [ell]
  simpa only [one_add_one_eq_two] using k

theorem length_field (s : Setup r) : r.width ≤ 8*r.m := by
  rw [width]
  counting [s.size,em r]

theorem hlarge (s : Setup r) (a : 1 < r.h) :
    r.h+5 = m.R.len r.ell := (s.key.resolve_left (fun u => a u.1.le)).2

theorem hscale (s : Setup r) (e : m.lang.boundary r.h v) :
    r.ell < 32*(v+1) := by
  apply edge_32 e
  rcases s.key with ⟨a,b⟩|⟨a,b⟩ <;> counting

theorem group_bits (s : Setup r) : m.R.len r.group ≤ 8*r.h := by
  obtain ⟨v,h⟩ := edge_exists s.small_h
  obtain ⟨u,e,g⟩ := shifted h 7
  norm_num at e g
  have b := s.groups.2.2
  rw [width] at b
  have a : r.group ≤ u := next_iff.mp (by
    rw [g]
    counting [s.hscale h,s.key.le s.ep,nn v])
  apply (lmono a).trans
  rw [((edge ..).mp e).1]
  counting [s.hp]

theorem chunks_fit (s : Setup r) (l : j*r.h < r.group) :
    j*m.R.len r.group + m.R.len r.group ≤ 32*r.ell := by
  obtain ⟨k,f⟩ := s.groups.1
  have a : j < k := lt_of_not_ge (fun t =>
    l (f.le.trans (mul_le_mul_of_nonneg_right t (nn _))))
  have g : r.group ≤ 4*r.ell := by
    have b := s.groups.2.2
    rw [width] at b
    counting [s.key.le s.ep,s.two]
  calc
    _ = (j+1)*m.R.len r.group := by ring
    _ ≤ k*(8*r.h) := mul_le_mul (step a) s.group_bits (nn _) (nn _)
    _ = 8*r.group := by rw [f]; ring
    _ ≤ _ := by counting

theorem power_cap (s : Setup r) (a : m.R.len x ≤ r.ell) : x ≤ m.R.len r.p := by
  have g : x < r.m+r.m+1 := lreflect (by
    rw [lodd]; exact lt_of_le_of_lt a (lt_add_one _))
  counting [s.room,nn r.b,nn r.m]

theorem trace_field (s : Setup r) (q : 1 < r.h) (a : j ≤ r.h)
    (e : m.lang.boundary j v) : 6*v+6*(v+1) ≤ r.ell := by
  obtain ⟨u,l⟩ := edge_exists s.small_h
  have t := edge_le l (((edge ..).mp e).1.le.trans a)
  counting [edge_16 l (s.hlarge q),nn u]
theorem key_value (s : Setup r) (q : 1 < r.h) (a : j ≤ r.h)
    (e : m.lang.boundary j v) (b : m.R.len x ≤ 6*(v+1)) : x < r.m := by
  obtain ⟨u,l⟩ := edge_exists s.small_h
  have t := edge_le l (((edge ..).mp e).1.le.trans a)
  apply lreflect
  rw [← ell r]
  counting [edge_16 l (s.hlarge q),nn u]

end Setup


end
end Rank.Engine

