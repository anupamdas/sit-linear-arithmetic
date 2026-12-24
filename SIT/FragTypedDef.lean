import SIT.FragTypedTree
import SIT.FragMatrixDef

/-!
# Two-sided recognition of sorted arity trees

The tree test is computed by the two bounded counters. The additional
conditions only inspect tags, cuts and subwords, with a fixed list of
argument sorts supplied by the grammar of each tag.
-/
namespace SIT.FragDef
open FragScan Words
open FragTable (Model)
variable {m : Model} {Γ : Ctx m.D} {x : WFn m.h Γ}

theorem Both.anyTag {D : Type} {R : FragBuss.Ops D} {Γ : Ctx D} (ts : List Tok)
    {P : Γ.X → Tok → Prop} (h : ∀ t, Both R Γ (fun i => P i t)) :
    Both R Γ (fun i => ∃ t ∈ ts, P i t) := by
  induction ts with
  | nil => exact ((Num.zero R Γ).eq (Num.zero R Γ)).neg.congr (by simp)
  | cons t ts ih => exact ((h t).or ih).congr (by simp)

theorem WNum.allInside (hx : WNum m.h Γ x) {P : Γ.X → m.R.Word → Prop}
    (h : ∀ {Δ : Ctx m.D} {ρ : Δ.X → Γ.X}, Ext Δ Γ ρ → ∀ {y : WFn m.h Δ}, WNum m.h Δ y →
      Both m.O Δ (fun i => P (ρ i) (y i))) :
    Both m.O Γ (fun i => ∀ y, Inside y (x i) → P i y) := by
  refine (hx.eachCut (Nat.le_refl 1) (F := fun i _ r => ∀ y q, r = y ⋄ q → P i y) ?_).congr ?_
  · intro Δ ρ e p r _ hr
    apply hr.eachCut (Nat.le_refl 1)
    intro Θ τ f y q hy _
    exact h (e.comp f) hy
  · intro i
    constructor
    · rintro f y ⟨p,q,he⟩
      exact f _ _ he _ _ rfl
    · rintro f p _ e y q rfl
      exact f _ ⟨p,q,e⟩

theorem WNum.formHead (hx : WNum m.h Γ x) :
    Both m.O Γ (fun i => FragScan.Grammar.Head (x i)) := by
  unfold FragScan.Grammar.Head
  apply Both.anyTag
  intro d
  refine (hx.cut (Nat.le_refl 1) (F := fun _ a _ => a = m.R.word [d]) ?_).congr ?_
  · intro Δ ρ e a u ha _
    exact ha.literal _
  · intro i
    exact ⟨fun ⟨_,u,e,h⟩ => ⟨u,h ▸ e⟩,fun ⟨u,e⟩ => ⟨_,u,e,rfl⟩⟩

end SIT.FragDef

namespace SIT.FragScan.Grammar.Tallies
open FragDef
open FragTable (Model)
variable (T : Tallies) {m : Model} {Γ : Ctx m.D} {x : WFn m.h Γ}

theorem candidate_def (hx : WNum m.h Γ x) :
    Both m.O Γ (fun i => T.candidate m (x i)) :=
  (T.tree_def hx).and hx.formHead

theorem args_def (bs : List Bool) (hx : WNum m.h Γ x) :
    Both m.O Γ (fun i => Args (T.candidate m) bs (x i)) := by
  induction bs generalizing Γ with
  | nil => exact hx.eq (WNum.empty m.h Γ)
  | cons b bs ih =>
    simp only [Args]
    apply hx.cut (Nat.le_refl 1)
    intro Δ ρ e a u ha hu
    refine Both.and ?_ (ih hu)
    cases b
    · exact ha.isName
    · exact T.candidate_def ha

theorem shape_def (hx : WNum m.h Γ x) :
    Both m.O Γ (fun i => Shape (T.candidate m) (x i)) := by
  unfold Shape
  apply Both.anyTag
  intro d
  refine (hx.cut (Nat.le_refl 1) (F := fun _ a u => a = m.R.word [d] ∧
    Args (T.candidate m) (slots d) u) ?_).congr ?_
  · intro Δ ρ e a u ha hu
    exact (ha.literal _).and (T.args_def _ hu)
  · intro i
    constructor
    · rintro ⟨_,u,e,rfl,h⟩
      exact ⟨_,e,h⟩
    · rintro ⟨u,e,h⟩
      exact ⟨_,_,e,rfl,h⟩

theorem form_def (hx : WNum m.h Γ x) :
    Both m.O Γ (fun i => T.form m (x i)) := by
  refine (T.candidate_def hx).and ?_
  apply hx.allInside
  intro Δ ρ e y hy
  exact (T.candidate_def hy).imp (T.shape_def hy)

end SIT.FragScan.Grammar.Tallies
