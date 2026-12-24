import SIT.FragPosRows
import SIT.FragWordName

/-!
# Strong induction on unary names in a positive fragment

A unary name of scale bounded by a word is determined by the scale of
a prefix of that word. Hence universal tests over these names can use
the sharply bounded scan of cuts. This remains true with a one-sided
existential predicate as the body of the scan.
-/

namespace SIT.FragDef
open FragBuss Semantics
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {Γ : Ctx D}
    {t u : WFn H Γ} {σ : Val D} {x : Γ.X} {P : Γ.X → H.ring.Word → Prop}

theorem WNum.isName (ht : WNum H Γ t) : Both R Γ (fun x => (t x).isName) :=
  (ht.raw.rmul H (Num.emb H Γ 16)).eq ht.scale

theorem WNum.digitName (ht : WNum H Γ t) (hu : WNum H Γ u) (b : Bool) :
    Both R Γ (fun x => RingOps.Word.digitName b (t x) (u x)) := by
  have hn : Num R Γ (fun x => (t x).nameFactor b) := by
    cases b
    · exact ht.raw
    · exact ht.scale
  exact ht.isName.and (hu.isName.and ((ht.raw.rmul H hn).eq hu.raw))

theorem WNum.longVar (ht : WNum H Γ t) (hi : 1 ≤ i) :
    WNum H Γ (fun x => FragWord.longVar H.ring (H.ind.weak hi) (t x)) :=
  ⟨ht.scale.rmul H (Num.emb H Γ 16),
    ht.scale.congr (fun x => (FragWord.Word.longVar_raw (H.ind.weak hi) (t x)).symm)⟩

theorem WNum.allName (ht : WNum H Γ t) (hi : 1 ≤ i)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn H Δ},
      WNum H Δ a → Sig R Δ (fun x => P (r x) (a x))) :
    Sig R Γ (fun x => ∀ a : H.ring.Word, a.isName → R.le a.scale (t x).scale → P x a) := by
  let name := FragWord.longVar H.ring (H.ind.weak hi)
  refine (ht.allCut hi (F := fun x a _ =>
    ¬R.le (name a).scale (t x).scale ∨ P x (name a)) ?_).congr ?_
  · intro Δ r e a b ha _
    exact ((ha.longVar hi).scale.le (ht.scale.lift e)).no.or (hf e (ha.longVar hi))
  · intro x
    constructor
    · intro h w hw le
      obtain ⟨p,rfl⟩ := (FragWord.Word.name_iff (H.ind.weak hi) w).mp hw
      have sp : R.le p.scale (t x).scale :=
        H.ring.trans (FragWord.Word.left_le_cat_scale (H.ind.weak hi)
          (H.ring.ticks p) (H.ring.word [.v])) le
      obtain ⟨a,b,eq,hs⟩ := FragWord.Word.split_at (H.ind.weak hi) (a := p) (c := t x) sp
      have eqw : FragWord.longVar H.ring (H.ind.weak hi) p = name a := by
        apply RingOps.Word.isName.raw_ext hw (FragWord.Word.longVar_name _ _)
        exact (FragWord.Word.longVar_raw _ p).trans (hs.trans (FragWord.Word.longVar_raw _ a).symm)
      rw [eqw] at le ⊢
      exact (h a b eq).resolve_left (fun n => n le)
    · intro h a _ _
      by_cases le : R.le (name a).scale (t x).scale
      · exact Or.inr (h _ (FragWord.Word.longVar_name _ a) le)
      · exact Or.inl le

theorem WNum.inductName (ht : WNum H Γ t) (hi : 1 ≤ i) (hx : Γ.sat σ x)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn H Δ},
      WNum H Δ a → Sig R Δ (fun y => P (r y) (a y)))
    (step : ∀ a : H.ring.Word, a.isName → R.le a.scale (t x).scale →
      (∀ c : H.ring.Word, c.isName → H.ring.LT c.scale a.scale → P x c) → P x a)
    (hn : (t x).isName) : P x (t x) := by
  let Q (y : Γ.X) (j : D) := ∀ a : H.ring.Word, a.isName →
    R.le a.scale (t y).scale → H.ring.LT (H.size a) j → P y a
  have hq : Sig R Γ.push (fun y => Q y.1 y.2) := by
    apply (ht.lift Γ.ext).allName hi (P := fun (y : Γ.push.X) a =>
      H.ring.LT (H.size a) y.2 → P y.1 a)
    intro Δ r e a ha
    refine ((ha.size.lt H ((Num.last R Γ).lift e)).no.or (hf (Γ.ext.comp e) ha)).congr ?_
    intro y
    constructor
    · exact fun h lt => h.resolve_left (fun n => n lt)
    · intro h
      exact Classical.or_iff_not_imp_left.mpr (fun g => h (Classical.byContradiction g))
  have hz : Q x R.zero := by
    intro a _ _ lt
    exact False.elim (lt (H.emb_zero ▸ H.ring.least _))
  have hs : ∀ j, Q x j → Q x (R.succ j) := by
    intro j ih a ha la lt
    have eq : R.succ j = H.ring.addFn j (H.ring.emb 1) := by rw [H.add_eq,H.emb_one]; rfl
    rw [eq] at lt
    apply step a ha la
    intro c hc lc
    have b := H.ring.trans (H.ring.le_of_lt lc) la
    have d : H.ring.LT (H.size c) (H.size a) := fun g => lc ((H.size_le hi a c).mp g)
    exact ih c hc b (H.ring.lt_of_lt_of_le d ((H.ring.lt_succ_iff _ _).mp lt))
  exact induct H hi hx (F := Q) hq hz hs _ (t x) hn (H.ring.refl _) (H.ring.lt_succ _)

/-- Paired trajectories may descend in both names. The second universal
scan stays at the same formula level as the first. -/
theorem WNum.inductNames (ht : WNum H Γ t) (hu : WNum H Γ u) (hi : 1 ≤ i) (hx : Γ.sat σ x)
    {P : Γ.X → H.ring.Word → H.ring.Word → Prop}
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a b : WFn H Δ},
      WNum H Δ a → WNum H Δ b → Sig R Δ (fun y => P (r y) (a y) (b y)))
    (step : ∀ a b : H.ring.Word, a.isName → b.isName → R.le a.scale (t x).scale →
      R.le b.scale (u x).scale → (∀ c d : H.ring.Word, c.isName → d.isName →
        H.ring.LT c.scale a.scale → H.ring.LT d.scale b.scale → P x c d) → P x a b)
    (hn : (t x).isName) (hm : (u x).isName) : P x (t x) (u x) := by
  let Q (y : Γ.X) (a : H.ring.Word) := ∀ b : H.ring.Word,
    b.isName → R.le b.scale (u y).scale → P y a b
  refine ht.inductName hi hx (P := Q) ?_ ?_ hn _ hm (H.ring.refl _)
  · intro Δ r e a ha
    apply (hu.lift e).allName hi (P := fun y b => P (r y) (a y) b)
    intro Θ s f b hb
    exact hf (e.comp f) (ha.lift f) hb
  · intro a ha la ih b hb lb
    apply step a b ha hb la lb
    intro c d hc hd lc ld
    exact ih c hc lc d hd (H.ring.trans (H.ring.le_of_lt ld) lb)

end SIT.FragDef
