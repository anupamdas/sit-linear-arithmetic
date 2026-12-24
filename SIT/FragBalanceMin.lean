import SIT.FragModelBalance
import SIT.FragScanCount

/-!
# Least prefix satisfying a two-sided test

The stage is the alternative between no match and a first match along
the current prefix. Both branches are sharply indexed by cuts. The
test on prefixes may itself be a non-strict first-level definition.
-/
namespace SIT.FragDef
open FragTable FragScan
variable {m : Model} {Γ : Ctx m.D} {w : WFn m.h Γ}

theorem WNum.existsPref (hw : WNum m.h Γ w) {P : Γ.X → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u : WFn m.h Δ},
      WNum m.h Δ u → Both m.O Δ (fun x => P (r x) (u x))) :
    Both m.O Γ (fun x => ∃ p, Pref p (w x) ∧ P x p) := by
  refine (hw.cut (Nat.le_refl _) (F := fun x p _ => P x p)
    (by intro Δ r e u v hu _; exact hp e hu)).congr ?_
  intro x
  exact ⟨fun ⟨p,q,e,h⟩ => ⟨p,⟨q,e⟩,h⟩,fun ⟨p,⟨q,e⟩,h⟩ => ⟨p,q,e,h⟩⟩

end SIT.FragDef

namespace SIT.FragScan
open FragTable FragDef FragCount
variable {m : Model} {P : m.R.Word → Prop}

private def first (P : m.R.Word → Prop) (w : m.R.Word) :=
  (∀ p, Pref p w → ¬P p) ∨
    ∃ p, Pref p w ∧ P p ∧ ∀ q, Pref q p → q ≠ p → ¬P q

private theorem first_def (hp : WTest m.h P) {Γ : Ctx m.D}
    {w : WFn m.h Γ} (hw : WNum m.h Γ w) :
    Both m.O Γ (fun x => first P (w x)) := by
  refine Both.or ?_ ?_
  · apply hw.allPref (P := fun _ p => ¬P p)
    intro Δ r e u hu
    exact (hp hu).neg
  · apply hw.existsPref (P := fun _ p => P p ∧ ∀ q, Pref q p → q ≠ p → ¬P q)
    intro Δ r e p p'
    apply (hp p').and
    apply p'.allPref (P := fun x q => q ≠ p x → ¬P q)
    intro Θ t g q q'
    exact (q'.eq (p'.lift g)).neg.imp (hp q').neg

theorem prefix_min (hp : WTest m.h P) {w : m.R.Word} (h : P w) :
    ∃ p, Pref p w ∧ P p ∧ ∀ q, Pref q w → P q → m.M.le p.scale q.scale := by
  have found : first P w := by
    apply wordInduction w (P := first P) (fun hw => (first_def hp hw).yes)
    · by_cases p : P m.stream.empty
      · refine Or.inr ⟨_,.refl _,p,?_⟩
        rintro q ⟨v,e⟩ ne
        exact (ne (m.stream.unit e.symm).1).elim
      · left
        rintro q ⟨v,e⟩
        rw [(m.stream.unit e.symm).1]
        exact p
    · rintro u a _ ha (none|⟨q,hq,hp',min⟩)
      · have before (q) (hq : Pref q (u ⋄ a)) (ne : q ≠ u ⋄ a) : ¬P q := by
          rcases Weight.pref_join hq ne with ⟨h,_⟩|⟨b,rfl,hb,nb⟩
          · exact none q h
          · rw [Weight.pref_one ha hb nb,rightId]
            exact none u (.refl _)
        by_cases p : P (u ⋄ a)
        · exact Or.inr ⟨_,.refl _,p,before⟩
        · left
          intro q hq
          by_cases eq : q = u ⋄ a
          · rw [eq]; exact p
          · exact before _ hq eq
      · exact Or.inr ⟨_,hq.extend _,hp',min⟩
  obtain ⟨p,hp',p',min⟩ := found.resolve_left (fun bad => bad w (.refl _) h)
  refine ⟨p,hp',p',?_⟩
  rintro q ⟨t,e⟩ g
  by_cases le : m.M.le p.scale q.scale
  · exact le
  obtain ⟨u,hu⟩ := hp'
  obtain ⟨z,hz,_⟩ := FragWord.Word.compare_le m.ind (e.symm.trans hu) (m.R.le_of_lt le)
  exact (min q ⟨z,hz⟩ (fun e => le (e ▸ m.R.refl _)) g).elim

theorem Weight.minimum {W : Weight m}
    (h : WTest m.h (fun p => m.R.LT (W.pos p) (W.neg p))) : W.Minimum :=
  fun _ _ neg => prefix_min h neg

end SIT.FragScan
