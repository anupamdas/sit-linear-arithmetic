import SIT.FragNodeLayout
import SIT.FragTypedDef
import SIT.FragPosRows

/-! # Local two-sided tests for the description table printer -/
namespace SIT.FragNode.Layout
open FragDef FragScan FragScan.Grammar Words
open FragTable (Model)

def NameDef (m : Model) (N : m.R.Word → m.R.Word → Prop) :=
  ∀ {Γ : Ctx m.D} {a z : WFn m.h Γ}, WNum m.h Γ a → WNum m.h Γ z →
    Both m.O Γ (fun x => N (a x) (z x))

variable {m : Model} {Γ : Ctx m.D} {N : m.R.Word → m.R.Word → Prop}
  {x y table : WFn m.h Γ}

theorem input_def (hN : NameDef m N) (b : Bool) (hr : WNum m.h Γ table)
    (hx : WNum m.h Γ x) (hy : WNum m.h Γ y) :
    Both m.O Γ (fun i => input N (table i) b (x i) (y i)) := by
  cases b
  · exact hN hx hy
  · exact (tallies.form_def hx).and (hr.lookup hx hy (Nat.le_refl 1))

theorem prefixed (ts : List Tok) (hx : WNum m.h Γ x)
    {P : Γ.X → m.R.Word → Prop}
    (h : ∀ {Δ : Ctx m.D} {ρ : Δ.X → Γ.X}, Ext Δ Γ ρ → ∀ {a : WFn m.h Δ},
      WNum m.h Δ a → Both m.O Δ (fun i => P (ρ i) (a i))) :
    Both m.O Γ (fun i => ∃ a, x i = m.R.word ts ⋄ a ∧ P i a) := by
  refine (hx.cut (Nat.le_refl 1) (F := fun i u a => u = m.R.word ts ∧ P i a) ?_).congr ?_
  · intro Δ ρ e u a hu ha
    exact (hu.literal ts).and (h e ha)
  · intro i
    exact ⟨fun ⟨_,a,he,rfl,ha⟩ => ⟨a,he,ha⟩,fun ⟨a,he,ha⟩ => ⟨_,a,he,rfl,ha⟩⟩

variable (L : Layout)

theorem parts_def (hN : NameDef m N) (d : Tok) (bs : List Bool)
    (hr : WNum m.h Γ table) (hx : WNum m.h Γ x) (hy : WNum m.h Γ y) :
    Both m.O Γ (fun i => L.parts N (table i) d bs (x i) (y i)) := by
  induction bs generalizing Γ with
  | nil => exact (hx.eq (WNum.empty m.h Γ)).and (hy.eq (WNum.empty m.h Γ))
  | cons b bs ih =>
    simp only [parts]
    apply hx.cut (Nat.le_refl 1)
    intro Δ ρ f a u ha hu
    refine (prefixed (L.pre d bs.length) (hy.lift f)
      (P := fun i w => ∃ z v, w = z ⋄ v ∧
        input N (table (ρ i)) b (a i) z ∧
        L.parts N (table (ρ i)) d bs (u i) v) ?_).congr ?_
    · intro Θ τ g w hw
      apply hw.cut (Nat.le_refl 1)
      intro Ω σ j z v hz hv
      have e := (f.comp g).comp j
      exact (input_def hN b (hr.lift e) (ha.lift (g.comp j)) hz).and
        (ih (hr.lift e) (hu.lift (g.comp j)) hv)
    · intro i
      constructor
      · rintro ⟨w,h,z,v,rfl,h₁,h₂⟩
        exact ⟨z,v,h,h₁,h₂⟩
      · rintro ⟨z,v,h,h₁,h₂⟩
        exact ⟨z ⋄ v,h,z,v,rfl,h₁,h₂⟩

theorem node_def (hN : NameDef m N) (hr : WNum m.h Γ table)
    (hx : WNum m.h Γ x) (hy : WNum m.h Γ y) :
    Both m.O Γ (fun i => L.node N (table i) (x i) (y i)) := by
  unfold node
  apply Both.anyTag
  intro d
  refine (prefixed [d] hx (P := fun i a => ∃ b, y i = m.R.word (L.header d) ⋄ b ∧
    L.parts N (table i) d (slots d) a b) ?_).congr ?_
  · intro Δ ρ f a ha
    apply prefixed (L.header d) (hy.lift f)
    intro Θ σ g b hb
    exact L.parts_def hN d _ (hr.lift (f.comp g)) (ha.lift g) hb
  · intro i
    exact ⟨fun ⟨a,h,b,g,u⟩ => ⟨a,b,h,g,u⟩,fun ⟨a,b,h,g,u⟩ => ⟨a,h,b,g,u⟩⟩

end SIT.FragNode.Layout
