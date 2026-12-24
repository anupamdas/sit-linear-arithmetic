import SIT.SharpNested

/-!
# Filling a rectangular tape from a partial causal relation

The actual prescription uses the least available value, with zero if
the relation is empty. Application-specific invariants may then be
verified on the resulting tape independently of its construction.
-/

namespace SIT.Sharp
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {Γ : Ctx D} {σ : Val D} {x : Γ.X}
  {a z d : D} {f g : D → Prop} {F : Γ.X → D → Prop}
  {T : Γ.X → D → D → D → D → Prop}

def Selected (R : Ops D) (z : D) (f : D → Prop) (d : D) :=
  (f d ∧ ∀ e, R.le e (R.len z) → f e → R.le d e) ∨
  (d = R.zero ∧ ∀ e, R.le e (R.len z) → ¬ f e)

theorem Selected.some_value (h : Selected R z f d) (yes : ∃ e, R.le e (R.len z) ∧ f e) : f d :=
  h.elim And.left (fun no => by obtain ⟨e,l,u⟩ := yes; exact False.elim (no.2 e l u))

theorem Selected.transfer (eqv : ∀ e, f e ↔ g e) : Selected R z f d ↔ Selected R z g d := by
  rw [funext (fun e => propext (eqv e))]

theorem Selected.definable {u c : Fn Γ} (hz : Num R Γ u) (hd : Num R Γ c) (hf : TestDef R Γ F) :
    Pred R Γ (fun y => Selected R (u y) (F y) (c y)) := by
  have id' : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩
  refine ((hf id' hd).and (hz.sharpAll (F := fun y e => F y e → R.le (c y) e) ?_)).or
    ((hd.eqS (Num.zero R Γ)).and (hz.sharpAll (F := fun y e => ¬ F y e) ?_))
  · intro Δ s k e he
    exact (hf k he).imp ((hd.lift k).leS he)
  · intro Δ s k e he
    exact (hf k he).neg

theorem Selected.unique (H : R.Models 0) {e : D} (bd : R.le d (R.len z)) (be : R.le e (R.len z))
    (h : Selected R z f d) (k : Selected R z f e) : d = e := by
  rcases h with ⟨fd,ld⟩|⟨ed,nd⟩ <;> rcases k with ⟨fe,le⟩|⟨ee,ne⟩
  · exact H.discrete.antisymm (ld e be fe) (le d bd fd)
  · exact absurd fd (ne d bd)
  · exact absurd fe (nd e be)
  · exact ed.trans ee.symm

theorem Selected.total (H : R.Models 0) (hx : Γ.sat σ x)
    (hf : Pred R Γ.push (fun y => F y.1 y.2)) (z : D) :
    ∃ d, R.le d (R.len z) ∧ Selected R z (F x) d := by
  by_cases yes : ∃ e, R.le e (R.len z) ∧ F x e
  · obtain ⟨e,b,f⟩ := yes
    obtain ⟨d,l,g,least⟩ := Sharp.least H (F := F) hx hf b f
    exact ⟨d,H.discrete.trans l b,Or.inl ⟨g,fun y _ fy =>
      Classical.byContradiction fun lt => least y lt fy⟩⟩
  · exact ⟨_,H.discrete.least _,Or.inr ⟨rfl,fun y l fy => yes ⟨y,l,fy⟩⟩⟩

/-- A partial, possibly multivalued causal prescription can always be
followed on every slot where a bounded answer is available. -/
theorem nestedFill (H : R.Models 0) {z t r : Fn Γ} (hx : Γ.sat σ x)
    (hz : Num R Γ z) (ht : Num R Γ t) (hr : Num R Γ r) (hT : QuadDef R Γ T)
    (htMax : R.le (t x) (R.len (z x))) (hrMax : R.le (r x) (R.len (z x)))
    (max : R.le (R.mul (t x) (r x)) (R.len (z x)))
    (cap : R.le (R.mul (R.mul (t x) (r x)) (R.len (R.len (z x)))) (R.len a))
    (r_ne : r x ≠ R.zero) (safe : NestedPrior R (z x) (t x) (r x) (T x)) :
    ∃ w, ∀ i j, ¬ R.le (t x) i → ¬ R.le (r x) j →
      ∃ d, Row R (z x) (R.mul (t x) (r x)) w (R.succ (R.add (R.mul i (r x)) j)) d ∧
        ((∃ e, R.le e (R.len (z x)) ∧ T x i j w e) → T x i j w d) := by
  let U := fun y i j w => Selected R (z y) (T y i j w)
  have defU : QuadDef R Γ U := by
    intro Δ s e i j w d hi hj hw hd
    apply Selected.definable (F := fun y => T (s y) (i y) (j y) (w y)) (hz.lift e) hd
    intro Θ u g b hb
    exact hT (e.comp g) (hi.lift g) (hj.lift g) (hw.lift g) hb
  have prior : NestedPrior R (z x) (t x) (r x) (U x) :=
    fun i j w v li lj same _ => Selected.transfer (safe i j w v li lj same)
  have defP : TransDef R Γ (fun _ _ _ _ => True) := by
    intro Δ s e i j w hi _ _
    exact (hi.eqS hi).congr fun _ => iff_true_intro rfl
  obtain ⟨w,_,_,_,writes⟩ := nestedTrace H (T := U) (P := fun _ _ _ _ => True)
    hx hz ht hr defU defP htMax hrMax max cap r_ne prior (fun _ => trivial)
    (fun _ _ _ _ => trivial) (by
      intro i j w _ _ _
      let e := Γ.ext.comp (Γ.push.ext.comp (Γ.push.push.ext.comp Γ.push.push.push.ext))
      have hi := (Num.last R Γ).lift
        (Γ.push.ext.comp (Γ.push.push.ext.comp Γ.push.push.push.ext))
      have hj := (Num.last R Γ.push).lift (Γ.push.push.ext.comp Γ.push.push.push.ext)
      have hw := (Num.last R Γ.push.push).lift Γ.push.push.push.ext
      have hd := Num.last R Γ.push.push.push
      obtain ⟨d,bd,p⟩ := Selected.total H (Γ := Γ.push.push.push)
        (F := fun y => T y.1.1.1 y.1.1.2 y.1.2 y.2)
        (Ctx.assign (Ctx.assign (Ctx.assign hx i) j) w) (hT e hi hj hw hd) (z x)
      exact ⟨d,bd,p,fun _ => trivial,fun _ be q => Selected.unique H be bd q p⟩)
  refine ⟨w,?_⟩
  intro i j li lj
  obtain ⟨d,rd,h⟩ := writes i j li lj
  exact ⟨d,rd,Selected.some_value h⟩

end SIT.Sharp
