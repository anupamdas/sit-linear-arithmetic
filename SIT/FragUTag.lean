import SIT.FragUWord
import SIT.FragTypedDef

/-!
# Uniform formula tests for a token at a position and for sorted subwords

The whole context is interpreted across all first-level functional models.
The bound on the number of iterations for a tag list is standard. Cuts
inside the model are tested directly on literal word codes.
-/

namespace SIT.FragU
open FragTable (Model)
open FragScan FragScan.Grammar Words
variable {Γ : Ctx} {x : WFn Γ} {j : Fn Γ}

theorem Pred.anyTag (ts : List Tok)
    {P : ∀ m, Γ.X m → Tok → Prop} (h : ∀ t, Pred Γ (fun m i => P m i t)) :
    Pred Γ (fun m i => ∃ t ∈ ts, P m i t) := by
  induction ts with
  | nil => exact ((Num.zero Γ).eq (Num.zero Γ)).neg.congr (by simp)
  | cons t ts ih => exact ((h t).or ih).congr (by simp)

theorem WNum.hasTag (hx : WNum Γ x) (ts : List Tok) :
    Pred Γ (fun m i => FragScan.Grammar.hasTag ts m (x m i)) := by
  unfold FragScan.Grammar.hasTag
  apply Pred.anyTag
  intro d
  exact hx.raw.eq (Num.emb _ (digit d))

theorem WNum.letterAt (hx : WNum Γ x) (hj : Num Γ j)
    {T : ∀ m : Model, m.R.Word → Prop}
    (ht : ∀ {Δ : Ctx} {u : WFn Δ}, WNum Δ u → Pred Δ (fun m i => T m (u m i))) :
    Pred Γ (fun m i => m.h.letterAt (Nat.le_refl 1) (T m) (x m i) (j m i)) := by
  apply hx.subword (G := fun m i u a _ => m.h.size u = j m i ∧ a.scale = m.R.emb 16 ∧ T m a)
  intro Δ r e u a v hu ha _
  exact (hu.size.eq (hj.lift e)).and ((ha.scale.eq (Num.emb _ 16)).and (ht ha))

theorem WNum.allInside (hx : WNum Γ x) {P : ∀ m : Model, Γ.X m → m.R.Word → Prop}
    (h : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {y : WFn Δ}, WNum Δ y →
      Pred Δ (fun m i => P m (ρ m i) (y m i))) :
    Pred Γ (fun m i => ∀ y, FragScan.Inside y (x m i) → P m i y) := by
  refine (hx.eachCut (F := fun m i _ r => ∀ y q, r = y ⋄ q → P m i y) ?_).congr ?_
  · intro Δ ρ e p r _ hr
    apply hr.eachCut
    intro Θ τ f y q hy _
    exact h (e.comp f) hy
  · intro m i
    constructor
    · rintro f y ⟨p,q,he⟩
      exact f _ _ he _ _ rfl
    · rintro f p _ e y q rfl
      exact f _ ⟨p,q,e⟩

theorem WNum.formHead (hx : WNum Γ x) :
    Pred Γ (fun m i => Head (x m i)) := by
  unfold Head
  apply Pred.anyTag
  intro d
  refine (hx.cut (F := fun m _ a _ => a = m.R.word [d]) ?_).congr ?_
  · intro Δ ρ e a u ha _
    exact ha.eq (WNum.word _ [d])
  · intro m i
    exact ⟨fun ⟨_,u,e,h⟩ => ⟨u,h ▸ e⟩,fun ⟨u,e⟩ => ⟨_,u,e,rfl⟩⟩

end SIT.FragU
