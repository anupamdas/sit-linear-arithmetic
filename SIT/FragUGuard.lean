import SIT.FragUExpr
import SIT.FragULines
import SIT.FragGuardWord
import SIT.FragWellBounds

/-!
# Uniform bounded tests for functional guards and variable restrictions

All quantification over names used by the instruction recognizer is
over literal substrings of the proposed guard. No lexical or grammar
assumption is made on the input words.
-/
namespace SIT.FragU
open FragTable FragScan Words FragMatrixScan

variable {Γ : Ctx} {x : WFn Γ}

theorem WNum.literal (hx : WNum Γ x) (ts : List Tok) :
    Pred Γ (fun m i => x m i = m.R.word ts) :=
  hx.eq (WNum.word Γ ts)

theorem WNum.tagCut (hx : WNum Γ x) (ts : List Tok)
    {P : ∀ m : Model, Γ.X m → m.R.Word → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {u v : WFn Δ}, WNum Δ u → WNum Δ v →
        Pred Δ (fun m i => P m (ρ m i) (u m i) (v m i))) :
    Pred Γ (fun m i => ∃ p r, x m i = p ⋄ m.R.word ts ⋄ r ∧ P m i p r) := by
  refine (hx.cut (F := fun m i p y => ∃ t r, y = t ⋄ r ∧
    (t = m.R.word ts ∧ P m i p r)) ?_).congr ?_
  · intro Δ ρ e p y hq hy
    apply hy.cut
    intro Λ τ j t r ht hr
    exact (ht.literal ts).and (hp (e.comp j) (hq.lift j) hr)
  intro m i
  constructor
  · rintro ⟨p,_,he,_,r,rfl,rfl,h⟩
    exact ⟨p,r,he,h⟩
  · rintro ⟨p,r,he,h⟩
    exact ⟨p,_,he,_,r,rfl,rfl,h⟩

theorem WNum.allTagCut (hx : WNum Γ x) (ts : List Tok)
    {P : ∀ m : Model, Γ.X m → m.R.Word → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {u v : WFn Δ}, WNum Δ u → WNum Δ v →
        Pred Δ (fun m i => P m (ρ m i) (u m i) (v m i))) :
    Pred Γ (fun m i => ∀ p r, x m i = p ⋄ m.R.word ts ⋄ r → P m i p r) :=
  (hx.tagCut ts (P := fun m i p r => ¬P m i p r)
    (by intro Δ ρ e u v hu hv; exact (hp e hu hv).neg)).neg.congr (by intro m i; simp)

theorem WNum.ends (hx : WNum Γ x) :
    Pred Γ (fun m i => Ends (x m i)) := by
  refine (hx.cut (F := fun m _ _ v => v = m.R.word [.tick])
    (by intro Δ ρ e u v _ hv; exact hv.literal [.tick])).neg.congr ?_
  intro m i
  constructor
  · exact fun h p he => h ⟨p,_,he,rfl⟩
  · rintro h ⟨p,_,he,rfl⟩
    exact h p he

theorem WNum.closed (hx : WNum Γ x) :
    Pred Γ (fun m i => Closed (x m i)) := by
  unfold Closed
  apply hx.allTagCut [.bd]
  intro Δ ρ e p r _ hr
  refine (hr.cut (F := fun _ _ u s => ∃ v t, s = v ⋄ t ∧
    (u.isName ∧ v.isName)) ?_).congr ?_
  · intro Λ τ j u s hu hs
    apply hs.cut
    intro Θ σ f v t hv _
    exact ((hu.lift f).isName).and (hv.isName)
  intro m i
  constructor
  · rintro ⟨u,_,he,v,t,rfl,hu,hv⟩
    exact ⟨u,v,t,hu,hv,he⟩
  · rintro ⟨u,v,t,hu,hv,he⟩
    exact ⟨u,_,he,v,t,rfl,hu,hv⟩

theorem WNum.absent (hx : WNum Γ x) :
    Pred Γ (fun m i => Absent (x m i)) := by
  refine (hx.tagCut (varWord 1) (P := fun _ _ p _ => Ends p)
    (by intro Δ ρ e u v hu _; exact hu.ends)).neg.congr ?_
  intro m i
  exact not_congr (exists_congr fun _ => exists_congr fun _ => and_comm)

private theorem WNum.doubleName (hx : WNum Γ x) :
    Pred Γ (fun m i => ∃ u r, u.isName ∧ x m i = u ⋄ u ⋄ r) := by
  refine (hx.cut (F := fun _ _ u s => ∃ v t, s = v ⋄ t ∧
    (u.isName ∧ u = v)) ?_).congr ?_
  · intro Δ ρ e u s hu hs
    apply hs.cut
    intro Θ σ f v t hv _
    exact ((hu.lift f).isName).and ((hu.lift f).eq hv)
  intro m i
  constructor
  · rintro ⟨u,_,he,_,r,rfl,hu,rfl⟩
    exact ⟨u,r,hu,he⟩
  · rintro ⟨u,r,hu,he⟩
    exact ⟨u,_,he,u,r,rfl,hu,rfl⟩

theorem WNum.wellBounds (hx : WNum Γ x) :
    Pred Γ (fun m i => WellBounds (x m i)) := by
  refine (hx.tagCut [.bd] (P := fun _ _ _ s => ∃ u r, u.isName ∧ s = u ⋄ u ⋄ r)
    (by intro Δ ρ e p r _ hr; exact hr.doubleName)).neg.congr ?_
  intro m i
  apply not_congr
  constructor
  · rintro ⟨p,_,he,u,r,hu,rfl⟩
    exact ⟨p,u,r,hu,he⟩
  · rintro ⟨p,u,r,hu,he⟩
    exact ⟨p,_,he,u,r,hu,rfl⟩

theorem WNum.bounded (hx : WNum Γ x) :
    Pred Γ (fun m i => Bounded (x m i)) := by
  refine Pred.and ?_ hx.wellBounds
  refine (hx.tagCut [.all] (P := fun _ _ p _ => p = p)
    (by intro Δ ρ e p r hp _; exact hp.eq hp)).neg.congr ?_
  intro m i
  simp

open FragCheck.Pattern FragPresentation FragPresentation.GuardWord ModelSchema

namespace WNum
variable {a b g : WFn Γ}

theorem active_def (hx : WNum Γ x) : Pred Γ (fun m y => Active (x m y)) :=
  (hx.isName).and (((hx.eq (WNum.word Γ (varWord 1))).neg).and
    (((hx.eq (WNum.word Γ (varWord 2))).neg).and
      (((hx.eq (WNum.word Γ (varWord 3))).neg).and
        (hx.eq (WNum.word Γ (varWord 4))).neg)))

theorem arg_def (hx : WNum Γ x) (ha : WNum Γ a) :
    Pred Γ (fun m y => Arg (x m y) (a m y)) :=
  (active_def ha).and (ha.eq hx).neg

theorem matches_def (hx : WNum Γ x) (ha : WNum Γ a) (hb : WNum Γ b)
    (hg : WNum Γ g) (e : Expr) :
    Pred Γ (fun m y => matchesE (x m y) (a m y) (b m y) (g m y) e) := by
  apply hg.eq
  apply WNum.expr (ρ := fun m y => env (x m y) (a m y) (b m y))
  intro j
  match j with
  | 0 => exact hx
  | 1 => exact ha
  | _+2 => exact hb

theorem unary_def (L : Fm) (hx : WNum Γ x) (ha : WNum Γ a) (hg : WNum Γ g) :
    Pred Γ (fun m y => Unary L (x m y) (a m y) (g m y)) := by
  have test := matches_def hx ha ha hg
  exact (test _).or ((test _).or ((test _).or ((test _).or (test _))))

theorem binary_def (L : Fm) (hx : WNum Γ x) (ha : WNum Γ a) (hb : WNum Γ b)
    (hg : WNum Γ g) : Pred Γ (fun m y => Binary L (x m y) (a m y) (b m y) (g m y)) :=
  (matches_def hx ha hb hg _).or ((matches_def hx ha hb hg _).or (matches_def hx ha hb hg _))

theorem guard (hx : WNum Γ x) (L : Fm) (hg : WNum Γ g) :
    Pred Γ (fun m y => Guard L (x m y) (g m y)) := by
  refine (active_def hx).and ((matches_def hx hx hx hg _).or ?_)
  apply hg.factor
  intro Δ r e a ha
  refine (arg_def (hx.lift e) ha).and ((unary_def L (hx.lift e) ha (hg.lift e)).or ?_)
  apply (hg.lift e).factor
  intro Θ s j b hb
  have k := e.comp j
  exact (arg_def (hx.lift k) hb).and (binary_def L (hx.lift k) (ha.lift j) hb (hg.lift k))

end WNum
end SIT.FragU
