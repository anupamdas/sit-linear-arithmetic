import Rank.GraphSlots

/-!
# First-order graphs for the functional vocabulary
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ}


open Frame

theorem Produces.combine {H : ∀ m : Engine, m.X → m.X → m.X}
    (a : Produces Γ f) (b : Produces Γ g)
    (p : ∀ i j l, 5 ≤ i → 5 ≤ j → 5 ≤ l →
      FormulaFor (fun d σ => σ l = H (outer d) (σ i) (σ j))) :
    Produces Γ (fun m x => H m (f m x) (g m x)) := by
  intro k e t i lo ki
  have l : 5 ≤ k := lo.trans ki.le
  have u := a (later t (Nat.le_succ _)) k l (Nat.lt_succ_self _)
  have v := b (later t (show k ≤ k+2 by omega)) (k+1) (by omega) (Nat.lt_succ_self _)
  apply ((u.impl ((v.impl (p k (k+1) i l (by omega) lo)).all (k+1))).all k).congr
  intro d σ
  simp only [fixed t le_rfl,fixed t (Nat.le_succ k),set_self,set_other ki.ne,
    set_other (Nat.lt_succ_self k).ne,set_other (ki.trans (Nat.lt_succ_self k)).ne]
  exact ⟨fun c => c _ rfl _ rfl,by rintro c _ rfl _ rfl; exact c⟩

theorem Produces.add (a : Produces Γ f) (b : Produces Γ g) :
    Produces Γ (fun m x => f m x+g m x) :=
  a.combine (H := fun _ x y => x+y) b
    (fun i j k _ _ _ => ⟨.atom (.add i j k),trivial,fun _ _ => eq_comm⟩)

theorem Produces.mul (a : Produces Γ f) (b : Produces Γ g) :
    Produces Γ (fun m x => f m x*g m x) :=
  a.combine (H := fun _ x y => x*y) b
    (fun i j k _ _ _ => ⟨.atom (.mul i j k),trivial,fun _ _ => eq_comm⟩)

theorem eval_three (i j k : ℕ) (a : 5 ≤ i) (b : 5 ≤ j) (c : 5 ≤ k)
    (u : Term) :
    FormulaFor (fun d σ => σ k = d.O.eval (σ ∘ (fun l => if l=0 then i else
      if l=1 then j else k)) u) := by
  let E (l : ℕ) := if l=0 then i else if l=1 then j else k
  have e : FragPresentation.Below (i+j+k+1) E := by
    refine ⟨by omega,?_⟩
    intro x
    unfold E FragPresentation.active
    split_ifs <;> constructor <;> omega
  obtain ⟨z,_,w,_,v⟩ := Blocks.Compiler.compile FragU.cleanLength (fun m => m.hl)
    (.eq (.var 2) u) rfl e
  exact ⟨_,w,fun d σ => v d.toWorld σ⟩

theorem Produces.msp (a : Produces Γ f) (b : Produces Γ g) :
    Produces Γ (fun m x => m.R.msp (f m x) (g m x)) :=
  a.combine (H := fun m => m.R.msp) b fun i j k u v w =>
    eval_three i j k u v w (.msp (.var 0) (.var 1))

theorem Produces.len (a : Produces Γ f) : Produces Γ (fun m x => m.R.len (f m x)) :=
  a.combine (H := fun m x _ => m.R.len x) a fun i j k u v w =>
    eval_three i j k u v w (.len (.var 0))

theorem Produces.half (a : Produces Γ f) : Produces Γ (fun m x => m.R.half (f m x)) :=
  a.combine (H := fun m x _ => m.R.half x) a fun i j k u v w =>
    eval_three i j k u v w (.half (.var 0))

theorem Produces.nat (n : ℕ) : Produces Γ (fun m _ => (n:m.X)) := by
  intro k e _ j _ _
  exact ⟨Numeral.num j n,Numeral.wf ..,fun d σ =>
    (d.std.num_iff ..).trans (by rw [Face.ground (m := outer d)])⟩


end
end Rank.Gap.Check

