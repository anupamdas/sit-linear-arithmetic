import SIT.FragDefFun
import SIT.FragLengthDef

/-!
# Bounded witnesses for actual unshared words

Two components are guessed for a word. Restricting the context to those
components which pass the scale and payload tests provides a genuine
word to the next construction. This also works for a nonstandard scale.
-/
namespace SIT.FragDef
open FragBuss Semantics
variable {D : Type} {R : Ops D} {i : Nat} {Γ : Ctx D} {n : Fn Γ}

theorem Num.exWord (H : R.Models i) (hi : 1 ≤ i) (hn : Num R Γ n)
    {F : Γ.X → H.ring.Word → Prop}
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {w : WFn H Δ},
      WNum H Δ w → Sig R Δ (fun x => F (r x) (w x))) :
    Sig R Γ (fun x => ∃ w, R.le w.scale (n x) ∧ F x w) := by
  let good (s u : D) := H.ring.Radix s ∧ H.ring.LT u s
  let body (x : Γ.X) (s u : D) := ∀ h : good s u, F x ⟨s,u,h.1,h.2⟩
  refine Sig.congr (P := fun x => ∃ s, R.le s (n x) ∧ ∃ u, R.le u s ∧
    good s u ∧ body x s u) ?_ ?_
  · apply hn.bind
    intro Δ r e s hs
    apply hs.bind
    intro Θ ρ f u hu
    have hk : Both R Θ (fun x => good (s (ρ x)) (u x)) :=
      ((hs.lift f).radix H hi).and (hu.lt H (hs.lift f))
    apply hk.yes.guard
    let g := Θ.subExt (fun x => good (s (ρ x)) (u x))
    let w : WFn H (Θ.sub (fun x => good (s (ρ x)) (u x))) := fun x => ⟨s (ρ x.val),u x.val,x.property.1,x.property.2⟩
    have hw : WNum H _ w := ⟨(hs.lift f).lift g,hu.lift g⟩
    exact (hf (e.comp (f.comp g)) hw).congr fun x => ⟨fun h _ => h,fun h => h x.property⟩
  intro x
  constructor
  · rintro ⟨s,hs,u,_,g,h⟩
    exact ⟨⟨s,u,g.1,g.2⟩,hs,h g⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨w.scale,hw,w.raw,H.ring.le_of_lt w.small,⟨w.radix,w.small⟩,fun _ => h⟩

/-- An unambiguous read of a word from a numerical code, including
    rejection of codes outside the sentinel domain. -/
theorem Num.readWord (H : R.Models i) (hi : 1 ≤ i) (hn : Num R Γ n)
    {F : Γ.X → H.ring.Word → Prop}
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {w : WFn H Δ},
      WNum H Δ w → Both R Δ (fun x => F (r x) (w x))) :
    Both R Γ (fun x => ∃ w, w.code = n x ∧ F x w) := by
  have pos := hn.exWord H hi (F := fun x w => w.code = n x ∧ F x w)
    (fun {_} {_} e {_} hw => ((hw.code.eq (hn.lift e)).and (hf e hw)).yes)
  have neg := hn.exWord H hi (F := fun x w => w.code = n x ∧ ¬F x w)
    (fun {_} {_} e {_} hw => ((hw.code.eq (hn.lift e)).and (hf e hw).neg).yes)
  constructor
  · refine pos.congr ?_
    intro x
    exact ⟨fun ⟨w,_,p⟩ => ⟨w,p⟩,fun ⟨w,e,p⟩ => ⟨w,e ▸ w.scale_le_code,e,p⟩⟩
  · refine ((hn.wordDomain H hi).no.or neg).congr ?_
    intro x
    constructor
    · rintro (h|⟨w,_,e,h⟩) ⟨v,g,k⟩
      · exact h ⟨v,g⟩
      · exact h ((FragWord.Word.code_inj (H.ind.weak hi) (g.trans e.symm)) ▸ k)
    intro h
    by_cases ex : ∃ w : H.ring.Word, w.code = n x
    · obtain ⟨w,e⟩ := ex
      exact .inr ⟨w,e ▸ w.scale_le_code,e,fun p => h ⟨w,e,p⟩⟩
    exact .inl ex
end SIT.FragDef
