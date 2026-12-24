import SIT.FragGuardMark

/-!
# Two-sided first-level test for the enlarged marking

We scan just the original sites. Each recognized guard has a fixed
standard bound on path length, so even the membership test inside
the guard uses a finite family of sharply bounded scans.
-/
namespace SIT.FragCheck.GuardMark
open FragDef FragPresentation FragScan FragScan.Grammar FragTable
noncomputable section
variable {m : Model} {Γ : Ctx m.D} {p u b g : WFn m.h Γ} {n : Fn Γ}

theorem under_def (L : Fm) (hn : Num m.O Γ n) (hg : WNum m.h Γ g) (hb : WNum m.h Γ b) :
    Both m.O Γ (fun i => under L (n i) (g i) (b i)) := by
  unfold under
  induction paths (Marking.guardHeight L + 6) with
  | nil => exact (hg.eq hg).neg.congr (by simp)
  | cons s ss ih =>
    exact ((Tree.Defined.reach (T := tree) (tallies.tree_defined m) hn hg hb s).or ih).congr (fun _ => by simp)

theorem extra_def (L : Fm) (hn : Num m.O Γ n) (hu : WNum m.h Γ u) (hb : WNum m.h Γ b) :
    Both m.O Γ (fun i => extra L (n i) (u i) (b i)) := by
  let Q (i : Γ.X) (x g a : m.R.Word) := Guard L x g ∧ tallies.form m a ∧
    (b i = m.R.word [.imp] ⋄ g ⋄ a ∨ under L (n i) g (b i))
  refine (hu.cut (Nat.le_refl 1) (F := fun i t v => t = m.R.word [.all] ∧
    ∃ x w, v = x ⋄ w ∧ ∃ d z, w = d ⋄ z ∧ d = m.R.word [.imp] ∧ ∃ g a, z = g ⋄ a ∧
      Q i x g a) ?_).congr ?_
  · intro Δ r e t v ht hv
    apply (ht.literal [.all]).and
    apply hv.cut (Nat.le_refl 1)
    intro Θ s f x w hx hw
    apply hw.cut (Nat.le_refl 1)
    intro Ξ ρ j d z hd hz
    apply (hd.literal [.imp]).and
    apply hz.cut (Nat.le_refl 1)
    intro Λ τ k y a hy ha
    have l := ((e.comp f).comp j).comp k
    have im := (WNum.word m.h Λ [.imp]).cat (hy.cat ha (Nat.le_refl 1)) (Nat.le_refl 1)
    exact (guard_def L (hx.lift (j.comp k)) hy).and ((tallies.form_def ha).and
      (((hb.lift l).eq im).or (under_def L (hn.lift l) hy (hb.lift l))))
  · intro i
    constructor
    · rintro ⟨_,_,h,rfl,x,_,rfl,_,_,rfl,rfl,g,a,rfl,hq⟩
      exact ⟨x,g,a,h,hq⟩
    · rintro ⟨x,g,a,h,hq⟩
      exact ⟨_,_,h,rfl,x,_,rfl,_,_,rfl,rfl,g,a,rfl,hq⟩

theorem marked_def (L : Fm) (hn : Num m.O Γ n) (hp : WNum m.h Γ p) (hb : WNum m.h Γ b)
    (d : Nat) : Both m.O Γ (fun i => marked L (p i) (n i) d (b i)) := by
  apply (Tree.Defined.marked (T := tree) (tallies.tree_defined m) hn hp hb d).or
  refine (someInside hp (P := fun i u =>
    tree.marked m (n i) (p i) d u ∧ extra L (n i) u (b i)) ?_).congr ?_
  · intro Δ r e u hu
    exact (Tree.Defined.marked (T := tree) (tallies.tree_defined m) (hn.lift e) (hp.lift e) hu d).and
      (extra_def L (hn.lift e) hu (hb.lift e))
  · intro i
    exact ⟨fun ⟨u,_,h⟩ => ⟨u,h⟩,fun ⟨u,h,g⟩ => ⟨u,Tree.marked_inside h,h,g⟩⟩

end
end SIT.FragCheck.GuardMark
