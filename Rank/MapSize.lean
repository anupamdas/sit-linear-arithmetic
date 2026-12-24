import Rank.Unshared

/-!
# Round the block length and preserve room for any fixed power
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {l a b c i j k v u n w g t x y p : m.X}


theorem rounded_length (e : m.lang.boundary i v) :
    m.R.len (16*(v+1)) = i+5 := by
  obtain ⟨y,d,h⟩ := shifted e 4
  norm_num at h d
  rw [← h,((edge ..).mp d).2]
  ring

theorem page_room (s : PieceSize l i)
    (gr : Roof (l+3) i g) (e : m.lang.boundary (m.R.half l) v)
    (pg : Roof (v+1) g p) (d : 64 ≤ l) :
    0 < p ∧ i < p ∧ m.R.len p ≤ m.R.half l + 4 := by
  have y := s.le (by counting)
  have t := gr.2.2
  have h := pg.2.2
  have q := pg.2.1
  have pp : 0 < p := by counting [nn v]
  have u := pg.1.pos pp
  have z := gr.2.1
  refine ⟨pp,by counting,?_⟩
  have il : m.R.len l ≤ m.R.half l + 1 := by
    have a : m.R.len (2*m.R.half l+1) = m.R.len (m.R.half l)+1 := ldouble1 _
    have b := (lmono (hfloor l).2).trans a.le
    exact b.trans (by gcongr; exact lle_self _)
  have eq := lreflect (x := l) (y := 2*(v+1)) (by
    rw [ldouble (by counting [nn v]),((edge ..).mp e).2]
    counting)
  have h1 : p ≤ 2*(2*(2*(v+1))) := by counting [nn v]
  apply (lmono h1).trans
  have f : 0 < v+1 := by counting [nn v]
  have b := mul_pos (show (0:m.X)<2 by norm_num) f
  rw [ldouble (by exact mul_pos (by norm_num) b),ldouble b,ldouble f,
    ((edge ..).mp e).2]
  counting

theorem fill_length (p' : 0 < p) (h : i < p) (pl : m.R.len p ≤ m.R.half l + 4)
    (d : 64 ≤ l) (a : k+1=l) (e : m.lang.boundary k u) (b : Roof (u+1) p t) :
    m.R.len (t+i) = l ∧ i < t+i ∧ 3 ≤ t+i ∧
    ∀ x, 8*m.R.len x ≤ l → p*x < t := by
  have f := b.2.1
  have g := b.2.2
  have e1 := ((edge ..).mp e).1
  have e2 := ((edge ..).mp e).2
  obtain ⟨ll,_⟩ := hfloor l
  have z : 2*p < u := lreflect (by rw [ldouble p',e1]; counting)
  have l1 : l ≤ m.R.len (t+i) := by rw [← a,← e2]; exact lmono (by counting [nn i])
  have l2 : m.R.len (t+i) ≤ l := by
    have y : t+i ≤ u+u+1 := by counting
    exact (lmono y).trans (by rw [lodd,e1,a])
  refine ⟨l2.antisymm l1,by counting [nn u],by counting [edge_lower e,nn i],?_⟩
  intro x r
  apply lreflect
  apply (lprod _ _).trans_lt
  have b := lmono f
  rw [e2,a] at b
  counting


end
end Rank.Engine

