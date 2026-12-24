import Rank.EveryAxiom

/-!
# Appending proof fragments that cite earlier translated lines
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


namespace Job

/-- The appended word may cite lines in the existing proof. -/
structure Added (D : Job m) (u v : T m) : Prop where
  good : holds v
  extra : ∃ t, v=u ⋄ t ∧ D.Funded t

theorem Added.keep (a : D.Added u v) (g : has u x) : has v x := by
  obtain ⟨_,e,_⟩ := a.extra
  rw [e]
  exact (S0 m).member_left g

theorem Added.refl (D : Job m) (h : holds u) : D.Added u u :=
  ⟨h,nil m,(Sharp.rightId u).symm,Funded.empty D⟩

theorem Paid.add (a : D.Paid x) (h : holds u) :
    ∃ v, D.Added u v ∧ has v x := by
  obtain ⟨t,g,k⟩ := a
  exact ⟨u ⋄ t,⟨join_holds h g.1,t,rfl,k⟩,(S0 m).member_right h.1
    ((S0 m).accept_member _ g)⟩

theorem Added.step (a : D.Added u v) (h : D.Fine x) (t : (S0 m).ok (lab m) v x) :
    D.Added u (snoc v x) ∧ proves (snoc v x) x := by
  have l := (S0 m).accept_snoc (lab m) a.good h.1.1.1.clean t
  refine ⟨⟨l.1,?_⟩,l⟩
  obtain ⟨w,e,g⟩ := a.extra
  have b : (S0 m).breakAt w := (S0 m).break_suffix (e ▸ a.good.1)
  exact ⟨snoc w x,by rw [e,snoc,snoc,Sharp.assoc,Sharp.assoc,Sharp.assoc],
    g.snoc h.2 b h.1.1.1.clean⟩

theorem Added.mp (a : D.Added u v) (h : D.Fine y)
    (k : has v (im x y)) (b : has v x) : D.Added u (snoc v y) ∧ proves (snoc v y) y :=
  a.step h ⟨h.1,.inr (.inl ⟨x,b,k⟩)⟩

theorem Added.gen (a : D.Added u v) (h : D.Name y) (f : D.Fine x)
    (b : has v x) : D.Added u (snoc v (al y x)) ∧ proves (snoc v (al y x)) (al y x) :=
  a.step (f.all h) ⟨(f.all h).1,.inr (.inr ⟨y,x,h.1,b,rfl⟩)⟩

def Copies (D : Job m) (v u : T m) := ∀ x, has v x → has u (D.p.U x)

theorem Copies.step (h : D.Copies v u) (f : holds v) (k : legal x)
    (g : D.Added u w) (e : has w (D.p.U x)) : D.Copies (snoc v x) w := by
  intro y q
  rcases (snoc_iff f.1 k).mp q with a|rfl
  · exact g.keep (h _ a)
  exact e

end Job

end
end Rank.Warp

