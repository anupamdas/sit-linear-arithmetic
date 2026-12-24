import SIT.ScanDef
import SIT.MatrixStandard
import SIT.UniformName
import SIT.UniformSchema

/-! Uniform bounded scans for the side conditions of induction. -/
namespace SIT.UniformB
open Param (Model Ctx Ext Proj WFun Fun)
open Scan Words MatrixScan

variable {Γ : Ctx} {x : WFun Γ}

theorem WNum.literal (hx : WNum Γ x) (k : Constants Γ) (ts : List Tok) :
    Pred Γ (fun m i => x m i = m.R.word ts) :=
  ((WordGraph.word k ts).test (idExt Γ) hx).congr fun _ _ => eq_comm

theorem WNum.tagCut (hx : WNum Γ x) (k : Constants Γ) (ts : List Tok)
    {P : ∀ m, Γ.X m → m.R.Word → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {u v : WFun Δ}, WNum Δ u → WNum Δ v →
        Pred Δ (fun m i => P m (ρ m i) (u m i) (v m i))) :
    Pred Γ (fun m i => ∃ p r, x m i = p ⋄ m.R.word ts ⋄ r ∧ P m i p r) := by
  refine (hx.cut k (P := fun m i p y => ∃ t r, y = t ⋄ r ∧
    (t = m.R.word ts ∧ P m i p r)) ?_).congr ?_
  · intro Δ ρ e p y hq hy
    apply hy.cut (k.lift e)
    intro Λ τ j t r ht hr
    exact (ht.literal (k.lift (e.comp j)) ts).and (hp (e.comp j) (hq.lift j) hr)
  intro m i
  constructor
  · rintro ⟨p,_,he,_,r,rfl,rfl,h⟩
    exact ⟨p,r,he,h⟩
  · rintro ⟨p,r,he,h⟩
    exact ⟨p,_,he,_,r,rfl,rfl,h⟩

theorem WNum.allTagCut (hx : WNum Γ x) (k : Constants Γ) (ts : List Tok)
    {P : ∀ m, Γ.X m → m.R.Word → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {u v : WFun Δ}, WNum Δ u → WNum Δ v →
        Pred Δ (fun m i => P m (ρ m i) (u m i) (v m i))) :
    Pred Γ (fun m i => ∀ p r, x m i = p ⋄ m.R.word ts ⋄ r → P m i p r) :=
  (hx.tagCut k ts (P := fun m i p r => ¬P m i p r)
    (by intro Δ ρ e u v hu hv; exact (hp e hu hv).neg)).neg.congr (by intro m i; simp)

theorem WNum.ends (hx : WNum Γ x) (k : Constants Γ) :
    Pred Γ (fun m i => Ends (x m i)) := by
  refine (hx.cut k (P := fun m _ _ v => v = m.R.word [.tick])
    (by intro Δ ρ e u v _ hv; exact hv.literal (k.lift e) [.tick])).neg.congr ?_
  intro m i
  constructor
  · exact fun h p he => h ⟨p,_,he,rfl⟩
  · rintro h ⟨p,_,he,rfl⟩
    exact h p he

theorem WNum.closed (hx : WNum Γ x) (k : Constants Γ) :
    Pred Γ (fun m i => Closed (x m i)) := by
  unfold Closed
  apply hx.allTagCut k [.bd]
  intro Δ ρ e p r _ hr
  refine (hr.cut (k.lift e) (P := fun _ _ u s => ∃ v t, s = v ⋄ t ∧
    (u.isName ∧ v.isName)) ?_).congr ?_
  · intro Λ τ j u s hu hs
    apply hs.cut (k.lift (e.comp j))
    intro Θ σ f v t hv _
    have k' := k.lift (e.comp (j.comp f))
    exact ((hu.lift f).isName k').and (hv.isName k')
  intro m i
  constructor
  · rintro ⟨u,_,he,v,t,rfl,hu,hv⟩
    exact ⟨u,v,t,hu,hv,he⟩
  · rintro ⟨u,v,t,hu,hv,he⟩
    exact ⟨u,_,he,v,t,rfl,hu,hv⟩

theorem WNum.absent (hx : WNum Γ x) (k : Constants Γ) :
    Pred Γ (fun m i => Absent (x m i)) := by
  refine (hx.tagCut k (varWord 1) (P := fun _ _ p _ => Ends p)
    (by intro Δ ρ e u v hu _; exact hu.ends (k.lift e))).neg.congr ?_
  intro m i
  exact not_congr (exists_congr fun _ => exists_congr fun _ => and_comm)

private theorem WNum.doubleName (hx : WNum Γ x) (k : Constants Γ) :
    Pred Γ (fun m i => ∃ u r, u.isName ∧ x m i = u ⋄ u ⋄ r) := by
  refine (hx.cut k (P := fun _ _ u s => ∃ v t, s = v ⋄ t ∧
    (u.isName ∧ u = v)) ?_).congr ?_
  · intro Δ ρ e u s hu hs
    apply hs.cut (k.lift e)
    intro Θ σ f v t hv _
    exact ((hu.lift f).isName (k.lift (e.comp f))).and ((hu.lift f).eq hv)
  intro m i
  constructor
  · rintro ⟨u,_,he,_,r,rfl,hu,rfl⟩
    exact ⟨u,r,hu,he⟩
  · rintro ⟨u,r,hu,he⟩
    exact ⟨u,_,he,u,r,rfl,hu,rfl⟩

theorem WNum.bounded (hx : WNum Γ x) (k : Constants Γ) :
    Pred Γ (fun m i => Bounded (x m i)) := by
  apply Pred.and
  · refine (hx.tagCut k [.all] (P := fun _ _ p _ => p = p)
      (by intro Δ ρ e p r hp _; exact hp.eq hp)).neg.congr ?_
    intro m i; simp
  · refine (hx.tagCut k [.bd] (P := fun _ _ _ s => ∃ u r, u.isName ∧ s = u ⋄ u ⋄ r)
      (by intro Δ ρ e p r _ hr; exact hr.doubleName (k.lift e))).neg.congr ?_
    intro m i
    apply not_congr
    constructor
    · rintro ⟨p,_,he,u,r,hu,rfl⟩
      exact ⟨p,u,r,hu,he⟩
    · rintro ⟨p,u,r,hu,he⟩
      exact ⟨p,_,he,u,r,hu,rfl⟩

end SIT.UniformB

namespace SIT.MatrixScan
open UniformB
open Param (Model Ctx Ext Proj WFun Fun)

variable {Γ : Ctx} {form : ∀ m : Model, m.R.Word → Prop} {n : Fun Γ}

theorem tests_bounded (k : Constants Γ)
    (hf : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {w : WFun Δ}, WNum Δ w →
      Pred Δ (fun m i => form m (w m i))) :
    ModelSchema.Bounded Γ (fun m _ => syntaxTests m (form m)) where
  k := k
  form := hf
  name := fun {_ _} e {_} hw => hw.isName (k.lift e)
  matrix := fun {_ _} e {_} hw =>
    (hf e hw).and ((hw.bounded (k.lift e)).and (hw.absent (k.lift e)))

theorem tests_within (k : Constants Γ) (hn : Num Γ n)
    (hf : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {w : WFun Δ}, WNum Δ w →
      Pred Δ (fun m i => m.M.le (w m i).scale (n m (ρ m i)) ∧ form m (w m i))) :
    ModelSchema.Bounded Γ (fun m i => (syntaxTests m (form m)).cap (n m i)) where
  k := k
  form := hf
  name := fun {_ _} e {_} hw => (hw.scale.le (hn.lift e)).and (hw.isName (k.lift e))
  matrix := fun {_ _} e {_} hw =>
    ((hf e hw).and ((hw.bounded (k.lift e)).and (hw.absent (k.lift e)))).congr
      fun _ _ => and_assoc

end SIT.MatrixScan
