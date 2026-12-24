import Bridge.ReplayRows

/-! # Sharp access to the literal cache, generalization and MP blocks -/
namespace SIT.Sharp.Recast.Padded
open Sharp.Padded
variable [View]
open FragDef Semantics Grammar Chronological
open Names (wrappedWord certificate truth truth_eq)
noncomputable section
variable {m : World} {p : m.R.Word} {W : List Nat} {d : Nat}
    {Γ : Ctx m.D} {R : Rows m}
    (u : Build.Data p d W) (g : Binary.Programs W)

omit [View] in
private theorem self (Γ : Ctx m.D) : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩

theorem major_reader (h : u.Readers Γ) : RowReader m Γ p (major u g) := by
  intro Δ r e s a _ ha _ F hF
  refine Pred.congr (P := fun z =>
    (∃ x y, Pair p (a z) x y ∧ F z (g.cache (u.raw x) (u.raw y))) ∨
    ((¬ ∃ x y, Pair p (a z) x y) ∧ F z m.stream.empty)) ?_ ?_
  · apply Pred.or
    · apply Pair.bindOn (h.input.lift e) ha
      intro Θ t l x y hx hy pair
      have r := (h.lift (e.comp l))
      apply u.read_raw r.get hx.toWordDef
        (fun z => Mark.line_retained _ _ (pair z).1)
        (P := fun z X => F (t z) (g.cache X (u.raw (y z))))
      intro Ξ v j X hX
      apply u.read_raw (r.lift j).get (hy.toWordDef.lift j)
        (fun z => Mark.line_retained _ _ (pair (v z)).2.1)
        (P := fun z Y => F (t (v z)) (g.cache (X z) Y))
      intro Λ _ k Y hY
      exact hF (l.comp (j.comp k)) (g.cache_def (hX.lift k) hY)
    · exact (Pair.none (h.input.lift e) ha).and (hF (self Δ) (WordDef.empty m Δ))
  · intro z
    constructor
    · rintro (⟨x,y,pair,f⟩|⟨no,f⟩)
      · exact ⟨_,.inl ⟨x,y,pair,rfl⟩,f⟩
      exact ⟨_,.inr ⟨no,rfl⟩,f⟩
    · rintro ⟨w,⟨x,y,pair,rfl⟩|⟨no,rfl⟩,f⟩
      · exact .inl ⟨x,y,pair,f⟩
      exact .inr ⟨no,f⟩

private theorem flag_def {x X Y : WFn m.h Γ} {F : Γ.X → m.R.Word → Prop}
    (hx : WordDef m Γ x) (hX : WordDef m Γ X) (hY : WordDef m Γ Y)
    (hF : Build.OnWords m Γ F) :
    Pred m.O Γ (fun z => F z (g.gen (truth (x z = m.R.word [.v])) (X z) (Y z))) := by
  have b := hx.eq (WordDef.word m Γ [.v])
  refine ((b.and (hF (self Γ) (g.gen_def true hX hY))).or
    (b.neg.and (hF (self Γ) (g.gen_def false hX hY)))).congr ?_
  intro z
  by_cases e : x z = m.R.word [.v]
  · simp [e,(truth_eq _).mpr e,truth]
  · simp [e,truth]

theorem first_reader (h : u.Readers Γ) (ax : RowReader m Γ p R) :
    RowReader m Γ p (first u g R) := by
  intro Δ r e s a hs ha seg F hF
  refine Pred.congr (P := fun z =>
    (Chronological.Axiom (a z) ∧ ∃ w, R (s z) (a z) w ∧ F z w) ∨
    (∃ x y, Gen (s z) (a z) x y ∧ ∃ v, u.name x (wrappedWord W v) ∧
      F z (g.gen (truth (x = m.R.word [.v])) v (u.raw y))) ∨
    (Apply (s z) (a z) ∧ F z (u.lifted (a z) ⋄ m.stream.sep))) ?_ ?_
  · apply ((Chronological.Axiom.defn ha).and (ax e hs ha seg hF)).or
    apply Pred.or
    · apply Gen.bindOn hs ha
      intro Θ t l x y hx hy gen
      have rr := h.lift (e.comp l)
      apply Build.Binds.raw (N := fun _ => u.name) (Γ := Θ) rr.name W (self Θ) hx.toWordDef
        (G := fun z X => F (t z) (g.gen (truth (x z = m.R.word [.v])) X (u.raw (y z))))
      intro Ξ v j X hX
      apply u.read_raw (rr.lift j).get (hy.toWordDef.lift j)
        (fun z => Mark.line_retained _ _ (gen_member (seg (t (v z))) (gen (v z))))
        (P := fun z Y => F (t (v z)) (g.gen (truth (x (v z) = m.R.word [.v])) (X z) Y))
      intro Λ i k Y hY
      exact flag_def g (F := fun z => F (t (v (i z)))) (hx.toWordDef.lift (j.comp k))
        (hX.lift k) hY (fun {_ _} b => hF ((l.comp (j.comp k)).comp b))
    · apply (Apply.defn hs ha).and
      apply u.reads h.get e ha (fun z => ⟨_,seg z⟩)
        (P := fun z w => F z (w ⋄ m.stream.sep))
      intro Θ t l w hw
      exact hF l (hw.cat (WordDef.sep m Θ))
  · intro z
    constructor
    · rintro (⟨ax,w,v,f⟩|⟨x,y,h,v,n,f⟩|⟨ap,f⟩)
      · exact ⟨w,.inl ⟨ax,v⟩,f⟩
      · exact ⟨_,.inr (.inl ⟨x,y,h,v,n,rfl⟩),f⟩
      exact ⟨_,.inr (.inr ⟨ap,rfl⟩),f⟩
    · rintro ⟨w,⟨ax,v⟩|⟨x,y,h,v,n,rfl⟩|⟨ap,rfl⟩,f⟩
      · exact .inl ⟨ax,w,v,f⟩
      · exact .inr (.inl ⟨x,y,h,v,n,f⟩)
      exact .inr (.inr ⟨ap,f⟩)

end
end SIT.Sharp.Recast.Padded
