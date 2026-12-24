import SIT.SharpDescribe

/-!
# Verifying the completed description tape

The invariant quantifies only over four small indices into a fixed
source and key tape. In particular the induction proof does not need
an existential quantifier for a fresh word or a fresh prefix tape.
-/
namespace SIT.Sharp.Queue
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {Γ : Ctx D} {x : Γ.X} {σ : Val D}
    {z sep n : Fn Γ} {K W : Γ.X → Test D} {L : Γ.X → Letters D}
    {V : Γ.X → D → D → D → D → Prop}

def Earlier (R : Ops D) (z sep n : D) (K : Test D) (L : Letters D) (W : Test D)
    (V : D → D → D → D → Prop) (p : D) :=
  ∀ j b s t, Slot R z sep n K L W j b s t → ¬ R.le p t → V j b s t

/-- The ambient bound is supplied by the sharp key index. It suffices
to define the invariant on valid slots. -/
theorem slotInductOn (H : R.Models 0) (hx : Γ.sat σ x) (hz : Num R Γ z)
    (idx : Indexed R (z x) (sep x) (n x) (K x) (L x) (W x))
    (test : QuadDef R Γ (fun y i a p q =>
      Slot R (z y) (sep y) (n y) (K y) (L y) (W y) i a p q → V y i a p q))
    (step : ∀ i a p q, Slot R (z x) (sep x) (n x) (K x) (L x) (W x) i a p q →
      Earlier R (z x) (sep x) (n x) (K x) (L x) (W x) (V x) p → V x i a p q) :
    ∀ i a p q, Slot R (z x) (sep x) (n x) (K x) (L x) (W x) i a p q → V x i a p q := by
  let Inv := fun y k =>
    ∀ i, R.le i (R.len (z y)) → ∀ a, R.le a (R.len (z y)) →
    ∀ p, R.le p (R.len (z y)) → ∀ q, R.le q (R.len (z y)) →
    ¬ R.le k q → Slot R (z y) (sep y) (n y) (K y) (L y) (W y) i a p q → V y i a p q
  have defI : Pred R Γ.push (fun y => Inv y.1 y.2) := by
    unfold Inv
    apply (hz.lift Γ.ext).sharpAll
    intro Δ _ e i hi
    apply (hz.lift (Γ.ext.comp e)).sharpAll
    intro Θ _ g a ha
    apply (hz.lift (Γ.ext.comp (e.comp g))).sharpAll
    intro Ψ _ h p hp
    apply (hz.lift (Γ.ext.comp (e.comp (g.comp h)))).sharpAll
    intro Ω _ l q hq
    let u := h.comp l
    let v := g.comp u
    let w := e.comp v
    have hk := (Num.last R Γ).lift w
    exact (hk.leS hq).neg.imp (test (Γ.ext.comp w) (hi.lift v) (ha.lift u) (hp.lift l) hq)
  let h := H.discrete
  have start : Inv x R.zero := fun _ _ _ _ _ _ _ _ lt => False.elim (lt (h.least _))
  have next (k : D) (ih : Inv x k) : Inv x (R.succ k) := by
    intro i bi a ba p bp q bq lt slot
    by_cases done : R.le k q
    · have qk := le_not_succ H lt
      apply step i a p q slot
      intro j b s t st prior
      obtain ⟨bj,bb,bs,bt⟩ := st.bounds H idx
      exact ih j bj b bb s bs t bt (fun bad =>
        prior (h.trans slot.2.2.1.1 (h.trans qk bad))) st
    · exact ih i bi a ba p bp q bq done slot
  have all := Sharp.induct H (F := Inv) hx defI start next (R.succ (n x))
  intro i a p q slot
  obtain ⟨bi,ba,bp,bq⟩ := slot.bounds H idx
  exact all i bi a ba p bp q bq slot.2.1 slot

theorem slotInduct (H : R.Models 0) (hx : Γ.sat σ x)
    (hz : Num R Γ z) (hs : Num R Γ sep) (hn : Num R Γ n)
    (hK : RuleDef R Γ K) (hL : TransDef R Γ L) (hW : RuleDef R Γ W)
    (hV : QuadDef R Γ V) (idx : Indexed R (z x) (sep x) (n x) (K x) (L x) (W x))
    (step : ∀ i a p q, Slot R (z x) (sep x) (n x) (K x) (L x) (W x) i a p q →
      Earlier R (z x) (sep x) (n x) (K x) (L x) (W x) (V x) p → V x i a p q) :
    ∀ i a p q, Slot R (z x) (sep x) (n x) (K x) (L x) (W x) i a p q → V x i a p q :=
  slotInductOn H (V := V) hx hz idx
    (fun {_ _} e {_ _ _ _} hi ha hp hq =>
      (Slot.defn hz hs hn hK hL hW e hi ha hp hq).imp (hV e hi ha hp hq)) step

/-- In the constructor step, a strictly shorter literal already has
an entry and satisfies the induction invariant. -/
theorem Earlier.shorter {z sep n i a p q j b : D} {K W : Test D} {L : Letters D}
    {V : D → D → D → D → Prop}
    (H : R.Models 0) (idx : Indexed R z sep n K L W)
    (slot : Slot R z sep n K L W i a p q) (ih : Earlier R z sep n K L W V p)
    (key : K j b) (short : ¬ R.le a b) :
    ∃ s t, Slot R z sep n K L W j b s t ∧ ¬ R.le p t ∧ V j b s t := by
  obtain ⟨s,t,st⟩ := idx.slot key
  have prior := idx.earlier H slot.2.1 st.2.1 slot.1 slot.2.2 key st.2.2 short
  exact ⟨s,t,st,prior,ih j b s t st prior⟩

end SIT.Sharp.Queue
