import Rank.Coordinates

/-!
# Moving an intact block in polynomial induction
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos}


open Blocks.Plain

def relocate (r : m.Page) (J : m.Source) (a : m.X) : m.Page :=
  ⟨J,a+r.b,r.m,r.h,r.group,r.page⟩

structure Movement (r : m.Page) (J : m.Source) (a : m.X) : Prop where
  original : Setup r
  legal : Clean r
  room : 4*(a+r.top)+1 ≤ m.R.len J.p
  digit : ∀ i, i < r.top → ∀ d, m.lang.nibble r.p i d ↔ m.lang.nibble J.p (a+i) d
  rows : ∀ c, Coincide (r.table c) (J.table c) r.base (32*a+r.base) (32*r.m)
  groups : ∀ c, Coincide (r.groups c) (J.groups c) r.base (32*a+r.base) (32*r.m)
  pages : ∀ c, Coincide (r.pages c) (J.pages c) r.base (32*a+r.base) (32*r.m)

namespace Movement
variable (v' : Movement r J a)
include v'

theorem setup : Setup (relocate r J a) := by
  have f := v'.room
  rw [top,← add_assoc] at f
  exact ⟨v'.original.size,f,v'.original.key,v'.original.groups,v'.original.pages⟩

theorem atDigit (l : i < r.m) (d : m.X) :
    m.lang.nibble (relocate r J a).p ((relocate r J a).b+i) d ↔
    m.lang.nibble r.p (r.b+i) d := by
  change m.lang.nibble J.p (a+r.b+i) d ↔ _
  rw [add_assoc,v'.digit _ (by rw [top]; gcongr)]

theorem recent (l : i < r.m) :
    (relocate r J a).recent i j d ↔ r.recent i j d := by
  obtain ⟨u,_,e,t⟩ := fill_exists r l.le
  rw [v'.setup.recent_iff (show (relocate r J a).fill i u from t),
    v'.original.recent_iff t]
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  exact exists_congr fun k => and_congr_right fun b =>
    and_congr Iff.rfl (v'.atDigit (by counting) d)

theorem keyAt (b : 1 < r.h) (l : j ≤ r.h) :
    (relocate r J a).keyAt t j x ↔ r.keyAt t j x := by
  obtain ⟨_,e⟩ := edge_exists (v'.original.small_h.mono l)
  rw [v'.setup.at_key b l e,v'.original.at_key b l e]

theorem key (b : 1 < r.h) (l : i < r.m) :
    (relocate r J a).key i x ↔ r.key i x := by
  rw [v'.setup.key_iff,v'.original.key_iff]
  apply exists_congr
  intro t
  refine and_congr Iff.rfl (and_congr (v'.keyAt b (nn _))
    (and_congr ?_ (v'.keyAt b le_rfl)))
  refine forall_congr' fun j => ?_
  change (j < r.h → _) ↔ _
  refine imp_congr_right fun g => ?_
  rw [v'.setup.keyStep_iff,v'.original.keyStep_iff]
  simp only [v'.keyAt b g.le,v'.keyAt b (step g),v'.recent l]
  rfl

theorem piece : (relocate r J a).piece i ↔ r.piece i := by
  rw [v'.setup.piece_iff,v'.original.piece_iff]
  rfl

omit v' in
theorem origin (r : m.Page) (J : m.Source) (a : m.X) :
    (relocate r J a).base = 32*a+r.base := by rw [base,base]; exact mul_add ..

omit v' in
theorem finish (r : m.Page) (J : m.Source) (a : m.X) :
    (relocate r J a).stop = 32*a+r.stop := by
  rw [stop,stop]
  change 32*(a+r.b+r.m)=_
  ring

omit v' in
theorem addr (r : m.Page) (J : m.Source) (a k j : m.X) :
    (relocate r J a).address k j = 32*a+r.address k j := by
  rw [address,address,origin,add_assoc]
  rfl

end Movement


end
end Rank.Engine

