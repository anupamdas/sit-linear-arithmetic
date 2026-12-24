import Rank.KeyBuild

/-!
# Equal keys and equal pieces in a polynomial-induction model
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {t u x y i j k : m.X}


def Joined (r : m.Page) (t u j : m.X) :=
  ∃ z, z ≤ r.m ∧ r.keyAt t j z ∧ r.keyAt u j z

theorem Setup.joined_scan (s : Setup r) (t u : m.X) : m.Scan (Joined r t u) := by
  unfold Joined
  apply s.small.ex
  apply Scan.and <;> apply Local.keyAt <;> scanning

theorem Setup.keyAt_limit (s : Setup r) (q : 1 < r.h)
    (a : j ≤ r.h) (h : r.keyAt t j x) : x ≤ r.m := by
  obtain ⟨v,e⟩ := edge_exists (s.small_h.mono a)
  exact (s.key_value q a e ((s.at_key q a e).mp h).1).le

theorem Setup.key_unique (s : Setup r) (q : 1 < r.h) (h : r.key i x) (g : r.key i y) :
    x = y := by
  obtain ⟨t,_,zt,st,ft⟩ := s.key_iff.mp h
  obtain ⟨u,_,zu,su,fu⟩ := s.key_iff.mp g
  suffices Joined r t u r.h by
    obtain ⟨_,_,l,n⟩ := this
    exact (s.keyAt_unique q le_rfl ft l).trans (s.keyAt_unique q le_rfl n fu)
  refine (s.joined_scan t u).step_induction s.small_h ⟨0,nn _,zt,zu⟩ ?_
  rintro j l ⟨z,_,a,b⟩
  obtain ⟨v,_,d,_,c,p,f⟩ := s.keyStep_iff.mp (st _ l)
  obtain ⟨w,_,e,_,c',p',f'⟩ := s.keyStep_iff.mp (su _ l)
  have eq := (s.keyAt_unique q l.le c a).trans (s.keyAt_unique q l.le b c')
  have de := s.recent_unique p p'
  subst w e
  exact ⟨_,s.keyAt_limit q (step l) f,f,f'⟩

theorem Setup.joined_previous (s : Setup r) (q : 1 < r.h) (a : j < r.h)
    (h : r.keyStep i t j) (g : r.keyStep k u j) (b : Joined r t u (j+1)) :
    Joined r t u j ∧ ∃ d, r.recent i j d ∧ r.recent k j d := by
  obtain ⟨_,_,l,n⟩ := b
  obtain ⟨v,vb,d,_,c,p,f⟩ := s.keyStep_iff.mp h
  obtain ⟨w,_,e,_,c',p',f'⟩ := s.keyStep_iff.mp g
  have eq := (s.keyAt_unique q (step a) f l).trans (s.keyAt_unique q (step a) n f')
  obtain ⟨rfl,de⟩ := unpair eq
  have e' := add_right_cancel de
  subst e
  exact ⟨⟨_,vb,c,c'⟩,_,p,p'⟩

theorem Setup.same_digits (s : Setup r) (q : 1 < r.h) (h : r.key i x) (g : r.key k x)
    (a : j < r.h) : ∃ d, r.recent i j d ∧ r.recent k j d := by
  obtain ⟨t,_,_,st,ft⟩ := s.key_iff.mp h
  obtain ⟨u,_,_,su,fu⟩ := s.key_iff.mp g
  have b := (s.joined_scan t u).down s.small_h (step a)
    ⟨x,s.keyAt_limit q le_rfl ft,ft,fu⟩
    fun _ _ l z => (s.joined_previous q l (st _ l) (su _ l) z).1
  exact (s.joined_previous q a (st _ a) (su _ a) b).2

theorem Setup.all_keys_fit (s : Setup r) (q : 1 < r.h) (c : Clean r)
    (a : i < r.m) (h : r.key i x) :
    x ≤ r.m ∧ r.localWidth*(m.lang.cantor x r.h+1) ≤ r.m := by
  obtain ⟨w,b,g,f⟩ := s.find_key q c a
  rw [s.key_unique q h g]
  exact ⟨b,f⟩

theorem address (r : m.Page) (x j : m.X) :
    r.address x j = r.base + r.localWidth*m.lang.cantor x j := rfl

theorem Setup.field_fits (s : Setup r) (q : 1 < r.h) (c : Clean r)
    (a : i < r.m) (h : r.key i x) (l : j ≤ r.h) :
    r.address x j+r.localWidth ≤ r.base+r.m := by
  have b := (s.all_keys_fit q c a h).2
  rw [address,add_assoc,add_le_add_iff_left]
  have v := mul_le_mul_of_nonneg_left (cantor_mono x l) (nn r.localWidth)
  rw [mul_add,mul_one] at b
  exact (add_le_add_right v _).trans b


end
end Rank.Engine

