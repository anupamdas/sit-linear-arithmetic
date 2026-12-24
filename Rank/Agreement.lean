import Rank.Zero
import SIT.FragPositiveSIT

/-!
# Both original descriptions of a formula are decidable on factors
-/

namespace Rank.Positive

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Rank.Print
open scoped SIT.Sharp
open SIT.FragLengthGraph (lengthF)
noncomputable section
variable {M : FragTable.Model} 


abbrev E (M : FragTable.Model) := Engine.ofSharp (Sharp.World.fromPositive M)
abbrev H (M : FragTable.Model) : (E M).Upper := (Sharp.World.fromPositive M).h
abbrev X (M : FragTable.Model) := Text (H M)
abbrev F {M : FragTable.Model} (x : X M) := (FragCheck.Fold.parser M).form x

theorem both {D : Type} {R : Ops D} {Γ : Ctx D} {P : Rel Γ} (h : Sharp.Pred R Γ P) :
    Both R Γ P := by
  have f : ∀ {P : Rel Γ}, Sharp.Pred R Γ P → Sig R Γ P := by
    rintro Q ⟨a,b,c,d⟩
    exact ⟨a,Formula.test_iff.mpr ⟨b,by rw [c];decide⟩,d⟩
  exact ⟨f h,f h.neg⟩

variable {Γ : Ctx M.D} {w u v : Γ.X → X M}

theorem wordDef (a : WNum M.h Γ w) : Sharp.WordDef (W (H M)) Γ w :=
  .ofNum ⟨a.scale,a.raw⟩

theorem counted (a : Sharp.Counted (W (H M)) Γ w)
    {l : Γ.X → X M} (p : WNum M.h Γ l) (q : WNum M.h Γ u) (_t : WNum M.h Γ v)
    (e : ∀ y, w y=(l y ⋄ u y) ⋄ v y) :
    Sharp.Counted (W (H M)) Γ u := by
  have d := a.left ((wordDef p).cat (wordDef q)) e
  exact d.right (wordDef p) (wordDef q) (fun _ => rfl)

local notation "one" => (Nat.le_refl 1)

theorem both_on_factors (a : Sharp.Counted (W (H M)) Γ w)
    (p : WNum M.h Γ w) (q : WNum M.h Γ u) :
    Both M.O Γ (fun y => Sharp.Inside (u y) (w y) ∧ (Formed (u y) ↔ F (u y))) := by
  refine (p.subword one (G := fun y l d v => w y = (l ⋄ d) ⋄ v ∧
    d=u y ∧ (Formed (h := H M) d ↔ F (M := M) d)) ?_).congr ?_
  · intro Δ r e l d v hl hd hv
    let P := fun y => w (r y) = (l y ⋄ d y) ⋄ v y
    have eq : Both M.O Δ P := (p.lift e).eq ((hl.cat hd one).cat hv one)
    apply eq.guard
    let f := Δ.subExt P
    have g := counted (a.lift (e.comp f)) (hl.lift f) (hd.lift f) (hv.lift f)
      (fun y => y.property)
    exact ((hd.lift f).eq (q.lift (e.comp f))).and
      ((both g.form).iff ((FragCheck.Fold.parser M).test (hd.lift f)))
  intro y
  constructor
  · rintro ⟨l,d,v,_,h,rfl,e⟩
    exact ⟨⟨l,v,h.trans (Sharp.assoc ..)⟩,e⟩
  · rintro ⟨⟨l,v,e⟩,f⟩
    have h := e.trans (Sharp.assoc ..).symm
    exact ⟨l,_,v,h,h,rfl,f⟩


end
end Rank.Positive

