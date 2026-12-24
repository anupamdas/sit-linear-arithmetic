import SIT.FragMatrixStandard
import SIT.FragPosName
import SIT.FragCheckDefCore

/-! Two-sided tests for literal names, variable absence and boundedness. -/
namespace SIT.FragDef
open FragTable (Model)
open FragScan Words FragMatrixScan

variable {m : Model} {Γ : Ctx m.D} {x : WFn m.h Γ}

theorem WNum.literal (hx : WNum m.h Γ x) (ts : List Tok) :
    Both m.O Γ (fun i => x i = m.R.word ts) :=
  hx.eq (WNum.word m.h Γ ts)

theorem WNum.tagCut (hx : WNum m.h Γ x) (ts : List Tok)
    {P : Γ.X → m.R.Word → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx m.D} {ρ : Δ.X → Γ.X}, Ext Δ Γ ρ →
      ∀ {u v : WFn m.h Δ}, WNum m.h Δ u → WNum m.h Δ v →
        Both m.O Δ (fun i => P (ρ i) (u i) (v i))) :
    Both m.O Γ (fun i => ∃ p r, x i = p ⋄ m.R.word ts ⋄ r ∧ P i p r) := by
  refine (hx.cut (Nat.le_refl 1) (F := fun i p y => ∃ t r, y = t ⋄ r ∧
    (t = m.R.word ts ∧ P i p r)) ?_).congr ?_
  · intro Δ ρ e p y hq hy
    apply hy.cut (Nat.le_refl 1)
    intro Λ τ j t r ht hr
    exact (ht.literal ts).and (hp (e.comp j) (hq.lift j) hr)
  intro i
  constructor
  · rintro ⟨p,_,he,_,r,rfl,rfl,h⟩
    exact ⟨p,r,he,h⟩
  · rintro ⟨p,r,he,h⟩
    exact ⟨p,_,he,_,r,rfl,rfl,h⟩

theorem WNum.allTagCut (hx : WNum m.h Γ x) (ts : List Tok)
    {P : Γ.X → m.R.Word → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx m.D} {ρ : Δ.X → Γ.X}, Ext Δ Γ ρ →
      ∀ {u v : WFn m.h Δ}, WNum m.h Δ u → WNum m.h Δ v →
        Both m.O Δ (fun i => P (ρ i) (u i) (v i))) :
    Both m.O Γ (fun i => ∀ p r, x i = p ⋄ m.R.word ts ⋄ r → P i p r) :=
  (hx.tagCut ts (P := fun i p r => ¬P i p r)
    (by intro Δ ρ e u v hu hv; exact (hp e hu hv).neg)).neg.congr (by intro i; simp)

theorem WNum.ends (hx : WNum m.h Γ x) :
    Both m.O Γ (fun i => Ends (x i)) := by
  refine (hx.cut (Nat.le_refl 1) (F := fun _ _ v => v = m.R.word [.tick])
    (by intro Δ ρ e u v _ hv; exact hv.literal [.tick])).neg.congr ?_
  intro i
  constructor
  · exact fun h p he => h ⟨p,_,he,rfl⟩
  · rintro h ⟨p,_,he,rfl⟩
    exact h p he

theorem WNum.closed (hx : WNum m.h Γ x) :
    Both m.O Γ (fun i => Closed (x i)) := by
  unfold Closed
  apply hx.allTagCut [.bd]
  intro Δ ρ e p r _ hr
  refine (hr.cut (Nat.le_refl 1) (F := fun _ u s => ∃ v t, s = v ⋄ t ∧
    (u.isName ∧ v.isName)) ?_).congr ?_
  · intro Λ τ j u s hu hs
    apply hs.cut (Nat.le_refl 1)
    intro Θ σ f v t hv _
    exact ((hu.lift f).isName).and (hv.isName)
  intro i
  constructor
  · rintro ⟨u,_,he,v,t,rfl,hu,hv⟩
    exact ⟨u,v,t,hu,hv,he⟩
  · rintro ⟨u,v,t,hu,hv,he⟩
    exact ⟨u,_,he,v,t,rfl,hu,hv⟩

theorem WNum.absent (hx : WNum m.h Γ x) :
    Both m.O Γ (fun i => Absent (x i)) := by
  refine (hx.tagCut (varWord 1) (P := fun _ p _ => Ends p)
    (by intro Δ ρ e u v hu _; exact hu.ends)).neg.congr ?_
  intro i
  exact not_congr (exists_congr fun _ => exists_congr fun _ => and_comm)

private theorem WNum.doubleName (hx : WNum m.h Γ x) :
    Both m.O Γ (fun i => ∃ u r, u.isName ∧ x i = u ⋄ u ⋄ r) := by
  refine (hx.cut (Nat.le_refl 1) (F := fun _ u s => ∃ v t, s = v ⋄ t ∧
    (u.isName ∧ u = v)) ?_).congr ?_
  · intro Δ ρ e u s hu hs
    apply hs.cut (Nat.le_refl 1)
    intro Θ σ f v t hv _
    exact ((hu.lift f).isName).and ((hu.lift f).eq hv)
  intro i
  constructor
  · rintro ⟨u,_,he,_,r,rfl,hu,rfl⟩
    exact ⟨u,r,hu,he⟩
  · rintro ⟨u,r,hu,he⟩
    exact ⟨u,_,he,u,r,rfl,hu,rfl⟩

theorem WNum.bounded (hx : WNum m.h Γ x) :
    Both m.O Γ (fun i => Bounded (x i)) := by
  apply Both.and
  · refine (hx.tagCut [.all] (P := fun _ p _ => p = p)
      (by intro Δ ρ e p r hp _; exact hp.eq hp)).neg.congr ?_
    intro i; simp
  · refine (hx.tagCut [.bd] (P := fun _ _ s => ∃ u r, u.isName ∧ s = u ⋄ u ⋄ r)
      (by intro Δ ρ e p r _ hr; exact hr.doubleName)).neg.congr ?_
    intro i
    apply not_congr
    constructor
    · rintro ⟨p,_,he,u,r,hu,rfl⟩
      exact ⟨p,u,r,hu,he⟩
    · rintro ⟨p,u,r,hu,he⟩
      exact ⟨p,_,he,u,r,hu,rfl⟩

end SIT.FragDef
