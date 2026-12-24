import Rank.Filler

/-!
# Pairing each original line with a filler and charging its exact cost
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


def gap (r : m.X) (w : T m) := space r (size w+12)
def grouped (r : m.X) (w : T m) := filler (gap r w) ⋄ line w
def widened (k : m.X) := 2*k+30

theorem line_len (x : T m) : size (line x) = size x+1 := by rw [line,cat,st]

theorem group_len (r : m.X) (w : T m) :
    size (grouped r w) = gap r w + (size w+12) := by
  rw [grouped,cat,filler_len,line_len]; ring

theorem group_multiple (e : Large r) (x : T m) : Mult r (size (grouped r x)) := by
  rw [group_len]
  exact (space_bounds (by simpa using e 0) _).2.2

theorem group_bound (e : Large r) (x : T m) : size (grouped r x) ≤ 3*(size x+1+r) := by
  have l : 12 < r := by simpa using e 12
  rw [group_len,gap]
  counting [(space_bounds (show 0 < r by simpa using e 0) (size x+12)).2.1,nn (size x)]

theorem group_band (e : Large r) (l : Band r k x) :
    Band r (widened k) (grouped r x) := by
  have q := group_multiple e x
  rw [group_len] at q
  have g := (Near.exact q 0).minus (l.1.add (Near.small _ le_rfl))
  exact ((filler_band g).join (l.join (Band.tag r .sep))).weaken (by unfold widened; counting)

def Includes (w v : T m) := ∀ x, has w x → has v x

theorem Includes.ok (h : Includes w v) (g : (S0 m).ok (lab m) w x) :
    (S0 m).ok (lab m) v x := by
  refine ⟨g.1,?_⟩
  rcases g.2 with a|⟨y,t,b⟩|⟨z,y,l,t,a⟩
  · exact .inl a
  · exact .inr (.inl ⟨y,h _ t,h _ b⟩)
  exact .inr (.inr ⟨z,y,l,h _ t,a⟩)

theorem Includes.left (h : Includes w v) (t : T m) : Includes w (v ⋄ t) :=
  fun _ a => (S0 m).member_left (h _ a)

theorem Includes.snoc (h : Includes w v) (e : (S0 m).breakAt w)
    (l : (S0 m).breakAt v) (a : legal x) : Includes (Warp.snoc w x) (Warp.snoc v x) := by
  intro y t
  rw [snoc_iff e a] at t
  rw [snoc_iff l a]
  exact t.imp_left (h y)

theorem append_group (r : m.X) (f : holds w) (g : holds v) (l : Includes w v)
    (a : legal x) (b : (S0 m).ok (lab m) w x) :
    holds (v ⋄ grouped r x) ∧ Includes (snoc w x) (v ⋄ grouped r x) := by
  let y := filler (gap r x)
  have h := join_holds g (filler_ok (gap r x))
  have t : v ⋄ grouped r x = snoc (v ⋄ y) x := by
    simp only [snoc,Sharp.assoc,y,grouped,line]
  rw [t]
  exact ⟨(S0 m).good_snoc h a ((l.left y).ok b),(l.left y).snoc f.1 h.1 a⟩


end
end Rank.Warp

