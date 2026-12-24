import SIT.SharpMarks

/-!
# Sharp induction over formula factors and sharp table lookup

The induction bound is a length. The quantified objects in each scan
are the actual subwords of a word with fixed census parameters.
-/
namespace SIT.Sharp
open FragDef Semantics FragCheck.Pattern
variable {m : World} {Γ : Ctx m.D} {σ : Val m.D} {x : Γ.X} {t r a b : WFn m.h Γ}
    {P : Γ.X → m.R.Word → Prop}

theorem Counted.allFactor (ht : Counted m Γ t)
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn m.h Δ},
      Counted m Δ a → Pred m.O Δ (fun y => P (r y) (a y))) :
    Pred m.O Γ (fun y => ∀ a, Occurs m.stream a (t y) → P y a) :=
  (ht.factor (P := fun y a => ¬P y a) (fun {_ _} e {_} ha => (hf e ha).neg)).neg.congr
    (fun _ => by simp)

theorem Counted.inductFactors (ht : Counted m Γ t) (hx : Γ.sat σ x)
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn m.h Δ},
      Counted m Δ a → Pred m.O Δ (fun y => P (r y) (a y)))
    (step : ∀ a, Occurs m.stream a (t x) →
      (∀ b, Occurs m.stream b (t x) → m.R.LT b.scale a.scale → P x b) → P x a) :
    ∀ a, Occurs m.stream a (t x) → P x a := by
  let Q (y : Γ.X) (j : m.D) := ∀ a, Occurs m.stream a (t y) → m.R.LT (m.h.size a) j → P y a
  have hq : Pred m.O Γ.push (fun y => Q y.1 y.2) := by
    apply (ht.lift Γ.ext).allFactor (P := fun (y : Γ.push.X) a => m.R.LT (m.h.size a) y.2 → P y.1 a)
    intro Δ r e a ha
    exact (((Num.last m.O Γ).lift e).leS ha.size).neg.imp (hf (Γ.ext.comp e) ha)
  have hz : Q x m.O.zero := by
    intro a _ lt
    exact False.elim (lt (m.h.emb_zero ▸ m.R.least _))
  have hs : ∀ j, Q x j → Q x (m.O.succ j) := by
    intro j ih a ha lt
    have eq : m.O.succ j = m.R.addFn j (m.R.emb 1) := by rw [m.h.add_eq,m.h.emb_one]; rfl
    rw [eq] at lt
    apply step a ha
    intro c hc lc
    have d : m.R.LT (m.h.size c) (m.h.size a) := fun g => lc ((size_le a c).mp g)
    exact ih c hc (m.R.lt_of_lt_of_le d ((m.R.lt_succ_iff _ _).mp lt))
  exact fun a ha => induct m.h hx (F := Q) hq hz hs _ a ha (m.R.lt_succ _)

theorem Counted.inductFactor (ht : Counted m Γ t) (hx : Γ.sat σ x)
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn m.h Δ},
      Counted m Δ a → Pred m.O Δ (fun y => P (r y) (a y)))
    (step : ∀ a, Occurs m.stream a (t x) →
      (∀ b, Occurs m.stream b a → m.R.LT b.scale a.scale → P x b) → P x a) :
    P x (t x) := by
  apply ht.inductFactors hx (P := P) hf _ _ (.self _ _)
  intro a ha ih
  exact step a ha (fun b hb => ih b (hb.trans ha))

theorem WordDef.entry (ha : WordDef m Γ a) :
    Pred m.O Γ (fun x => m.stream.entry (a x)) :=
  ha.clean.and (ha.eq (.empty m Γ)).neg

theorem WordDef.row (ht : WordDef m Γ t) (hr : WordDef m Γ r)
    (ha : WordDef m Γ a) (hb : WordDef m Γ b) :
    Pred m.O Γ (fun x => m.stream.row (t x) (r x) (a x) (b x)) :=
  hr.breakAt.and (ha.entry.and (hb.entry.and
    (ht.segment ((hr.push (.empty m Γ)).push ha) hb)))

theorem WordDef.lookup (ht : WordDef m Γ t) (ha : WordDef m Γ a) (hb : WordDef m Γ b) :
    Pred m.O Γ (fun x => m.stream.lookup (t x) (a x) (b x)) := by
  refine (ht.cut (F := fun x r _ => m.stream.row (t x) r (a x) (b x)) ?_).congr ?_
  · intro Δ s e u v hu _
    exact (ht.lift e).row hu (ha.lift e) (hb.lift e)
  intro x
  constructor
  · exact fun ⟨r,_,_,k⟩ => ⟨r,k⟩
  · rintro ⟨r,h⟩
    have f := m.stream.segment_before h.2.2.2 (m.stream.push_break _ _) h.2.1.1
    have hr := m.stream.segment_before f h.1 m.stream.clean_empty
    obtain ⟨v,hv⟩ := hr.2.2
    rw [m.stream.assoc,m.stream.assoc] at hv
    exact ⟨r,_,hv,h⟩

end SIT.Sharp
