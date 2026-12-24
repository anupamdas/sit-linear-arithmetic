import Rank.CheckBinders

/-!
# Translating arithmetic expressions with explicit fresh output slots
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ}


open Frame

/-- The result slot is below the next free variable. Slots above four
are directly usable by the bounded compiler. -/
def Produces (Γ : Frame) (f : Expression Γ) :=
  ∀ {k} {e : Γ.Layout}, Γ.placed k e → ∀ j, 5 ≤ j → j < k →
    FormulaFor (fun d σ => σ j = f (outer d) (e d σ))

theorem FormulaFor.equality (i j : ℕ) : FormulaFor (fun _ σ => σ i=σ j) :=
  ⟨Form.eq i j,trivial,fun _ _ => Iff.rfl⟩

theorem Produces.place {H : ∀ d : Outside, Γ.Args (outer d) → Y d → Prop}
    (u : Produces Γ f) (a : Γ.placed k e) (h : 5 ≤ k)
    (v : FormulaFor (fun d σ => H d (e d σ) (σ k))) :
    FormulaFor (fun d σ => H d (e d σ) (f (outer d) (e d σ))) := by
  apply (((u (later a (Nat.le_succ _)) k h (Nat.lt_succ_self _)).impl v).all k).congr
  intro d σ
  simp only [fixed a le_rfl,set_self]
  exact ⟨fun b => b _ rfl,by rintro b _ rfl; exact b⟩

theorem Produces.single {H : ∀ d : Outside, Y d → Prop} (a : Produces Γ f)
    (p : ∀ i, 5 ≤ i → FormulaFor (fun d σ => H d (σ i)))
    (e' : Γ.placed k e) : FormulaFor (fun d σ => H d (f (outer d) (e d σ))) :=
  a.place (H := fun d _ => H d) (later e' (Nat.le_add_right k 5))
    (Nat.le_add_left ..) (p _ (Nat.le_add_left ..))

theorem Produces.inspect {H : ∀ d : Outside, Y d → Y d → Prop} (a : Produces Γ f)
    (c : Produces Γ g)
    (p : ∀ i j, 5 ≤ i → 5 ≤ j → FormulaFor (fun d σ => H d (σ i) (σ j)))
    (e' : Γ.placed k e) :
    FormulaFor (fun d σ => H d (f (outer d) (e d σ)) (g (outer d) (e d σ))) := by
  let n := k+5
  have r : 5 ≤ n := Nat.le_add_left ..
  have l := later e' (Nat.le_add_right k 5)
  apply a.place (H := fun d x y => H d y (g _ x)) l r
  apply (((c (later l (show n ≤ n+2 by omega)) (n+1) (by omega)
    (Nat.lt_succ_self _)).impl (p n (n+1) r (by omega))).all (n+1)).congr
  intro d σ
  simp only [fixed l (show k+5 ≤ n+1 by omega),set_self,set_other (Nat.lt_succ_self n).ne]
  exact ⟨fun b => b _ rfl,by rintro b _ rfl; exact b⟩

theorem Produces.eq (a : Produces Γ f) (c : Produces Γ g) :
    Reads Γ (fun m x => f m x = g m x) :=
  fun e => a.inspect (H := fun _ => Eq) c (fun i j _ _ => FormulaFor.equality i j) e

theorem Produces.le (a : Produces Γ f) (c : Produces Γ g) :
    Reads Γ (fun m x => f m x ≤ g m x) :=
  fun e => a.inspect (H := fun _ x y => x≤y) c
    (fun i j _ _ => ⟨.atom (.le i j),trivial,fun _ _ => Iff.rfl⟩) e


end
end Rank.Gap.Check

