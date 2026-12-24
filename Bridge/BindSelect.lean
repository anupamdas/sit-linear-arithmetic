import Bridge.BindMatch
import SIT.SharpWordIntervals

/-! # Sharp search for an instantiated guard pattern -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open FragDef FragCheck.Pattern Words FragLengthGraph
noncomputable section
variable {m : World} {Γ : Ctx m.D} {t : Tree}
    {B a b : m.R.Word} {ρ σ : Nat → m.R.Word}

theorem Matches.unique (ht : t ∈ patterns) (h : Matches B t ρ a) (g : Matches B t σ b) :
    ρ = σ ∧ a = b := by
  obtain ⟨e,v,w⟩ := (h.binder ht).unique (g.binder ht)
  refine ⟨funext fun j => ?_,w⟩
  by_cases hj : j ∈ 0 :: t.used
  · rcases List.mem_cons.mp hj with rfl|hj
    · exact e
    exact Bind.unique ht h.2.1 g.2.1 v j hj
  rw [h.1.2 j hj,g.1.2 j hj]

omit [View] in
theorem Tree.read_word {f : Γ.X → Nat → m.R.Word} (hf : ∀ i, WordDef m Γ (fun y => f y i))
    (t : Tree) : WordDef m Γ (fun y => t.eval (f y)) := by
  induction t with
  | input i => exact hf i
  | lit i => exact WordDef.word m Γ (varWord i)
  | fixed a => exact WordDef.word m Γ (word a)
  | one d _ ih => exact (WordDef.word m Γ [d]).cat ih
  | two d _ _ ih jh => exact (WordDef.word m Γ [d]).cat (ih.cat jh)
  | three d _ _ _ ih jh kh => exact (WordDef.word m Γ [d]).cat (ih.cat (jh.cat kh))

omit [View] in
theorem Valid.read {f : Γ.X → Nat → m.R.Word} (hf : ∀ i, WordDef m Γ (fun y => f y i))
    (t : Tree) : Pred m.O Γ (fun y => Valid t (f y)) := by
  apply (hf 0).active_def.and
  apply test_all t.used (P := fun y j => j ≠ 0 → Syntax.GuardTests.Arg (f y 0) (f y j))
  intro i _
  by_cases h : i=0
  · exact ((hf 0).eq (hf 0)).congr (fun _ => by simp [h])
  · exact ((hf 0).arg_def (hf i)).congr (fun _ => by simp [h])

theorem Matches.bind {v : WFn m.h Γ} (hv : Counted m Γ v) (t : Tree)
    {Q : Γ.X → (Nat → m.R.Word) → m.R.Word → Prop}
    (k : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {f : Δ.X → Nat → m.R.Word} {w : WFn m.h Δ},
      (∀ i, WordDef m Δ (fun y => f y i)) → WordDef m Δ w →
        Pred m.O Δ (fun y => Q (r y) (f y) (w y))) :
    Pred m.O Γ (fun y => ∃ f w, Matches (v y) t f w ∧ Q y f w) := by
  refine (gather (D := Counted m) (fun {_ _ _ _} h e => h.lift e) (0::t.used) hv
    (R := fun y _ u => Occurs m.stream u (v y))
    (fun _ _ {_ _} e {_} h => (hv.lift e).factor h)
    (Q := fun y f => Valid t f ∧ ∃ w, Occurs m.stream w (v y) ∧
      (Syntax.exam m).matrix w ∧ v y = m.R.word [.all] ⋄ f 0 ⋄ m.R.word [.imp] ⋄ t.eval f ⋄ w ∧
      Q y f w) ?_).congr ?_
  · intro Δ r e f hf
    have g := fun i => (hf i).toWordDef
    apply (Valid.read g t).and
    apply (hv.lift e).factor
    intro Θ s l w hw
    have h := fun i => (g i).lift l
    have rhs := (WordDef.word m Θ [.all]).cat ((h 0).cat
      ((WordDef.word m Θ [.imp]).cat ((Tree.read_word (f := fun y => f (s y)) h t).cat hw.toWordDef)))
    exact (hw.matrix lengthF).and (((hv.lift (e.comp l)).toWordDef.eq rhs).and
      (k (e.comp l) h hw.toWordDef))
  · intro y
    constructor
    · rintro ⟨f,g,h,w,_,p,q,r⟩
      exact ⟨f,w,⟨g,h,p,q⟩,r⟩
    · rintro ⟨f,w,⟨g,h,p,q⟩,r⟩
      exact ⟨f,g,h,w,⟨m.R.word [.all] ⋄ f 0 ⋄ m.R.word [.imp] ⋄ t.eval f,m.stream.empty,
        by change v y = (_ ⋄ _ ⋄ _ ⋄ _) ⋄ w ⋄ m.stream.empty; rw [rightId]; simp only [assoc,q]⟩,p,q,r⟩

end
end SIT.Sharp.Recast.Node.Bind
