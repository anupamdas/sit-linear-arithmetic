import Rank.Pairs

/-!
# The second ambient induction produces a proof occupying whole pages
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


theorem included_elem {A : Type} [Variables m A] [Boxed m A] {f g : A → T m}
    (h : WD f) (s : WD g) : m.E (fun x => Includes (f x) (g x)) :=
  members_elem h (r := fun x w => has (g x) w)
    (s.lift.has (WD.text (Part.id m).snd.term))

namespace Job
variable (D : Job m)
def Spaced (k : m.X) (v : T m) := ∃ y : T m,
  size y ≤ 3*D.fee v ∧ holds y ∧ Includes v y ∧
    Mult D.r (size y) ∧ Band D.r (widened k) y

theorem spaced_elem {A : Type} [Variables m A] [Boxed m A] {f : A → T m}
    (k : m.X) (h : WD f) : m.E (fun x => D.Spaced k (f x)) := by
  unfold Spaced
  apply WD.ex ((Dfn.const 3).mul (h.fee D))
  have t : WD (fun x : A × m.X => text x.2) := WD.text (Part.id m).snd.term
  exact t.holds.and ((included_elem h.lift t).and
    ((mult_elem (.const D.r) t.size).and (band_elem (.const _) (.const _) t)))

theorem progression (k : m.X) : m.E (fun n => ∀ w : T m, size w ≤ n →
    holds w → D.LinesNear k w → D.Spaced k w) := by
  apply WD.all (Part.id m).term
  have t : WD (fun x : m.X × m.X => text x.2) := WD.text (Part.id m).snd.term
  exact t.holds.imp ((D.lines_elem (.const _) t).imp (D.spaced_elem k t))

theorem initial (k : m.X) : D.Spaced k (nil m) := by
  exact ⟨nil m,by rw [se]; exact nn _,(S0 m).good_empty,fun _ h => h,
    by rw [se]; exact .zero _,.length _ ((se _).le.trans (nn _))⟩

variable {D}
theorem spacing_step (h : D.Spaced k v) (g : holds v) (t : legal x)
    (l : (S0 m).ok (lab m) v x) (b : Band D.r k x) : D.Spaced k (snoc v x) := by
  obtain ⟨u,z,f,c,e,q⟩ := h
  obtain ⟨a,keeps⟩ := append_group D.r g f c t l
  refine ⟨_,?_,a,keeps,?_,q.aligned (group_band D.p.large b) e⟩
  · rw [cat,snoc,D.fee_snoc _ t]
    counting [group_bound (r := D.r) D.p.large x]
  rw [cat]
  exact e.add (group_multiple D.p.large _)

theorem spacing (f : holds w) (h : D.LinesNear k w) : D.Spaced k w := by
  refine (D.progression k).strong (n := size w) ?_ w le_rfl f h
  intro i _ ih t a g l
  by_cases b : t = nil m
  · subst t; exact D.initial _
  obtain ⟨v,x,rfl,u,z,p⟩ := previous_line g b
  have d : D.LinesNear k v := fun y r => l _ ((snoc_iff u.1 z).mpr (.inl r))
  have c := ih _ (snoc_le a).1 v le_rfl u d
  exact spacing_step c u z p (l _ ((snoc_iff u.1 z).mpr (.inr rfl)))

end Job

end
end Rank.Warp

