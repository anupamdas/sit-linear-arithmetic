import Bridge.AxiomMatch
import Bridge.NamePlan

/-! # Sharp reading of every entry in a matched diagram -/
namespace SIT.Sharp.Recast.Axiom
variable [View]
open FragDef Grammar Words FragLengthGraph FragCheck.Pattern
noncomputable section
variable {m : World} {Γ : Ctx m.D} {ρ : Γ.X → Env m}
  {a : WFn m.h Γ} {s : Scheme} {w : Term → Bool}

def CountedEnv (m : World) (Γ : Ctx m.D) (ρ : Γ.X → Env m) :=
  ∀ j, Counted m Γ (fun y => ρ y j)

omit [View] in
theorem Term.read_eval (h : CountedEnv m Γ ρ) (i : Term) :
    WordDef m Γ (fun y => i.eval (ρ y)) := by
  induction i with
  | name | arg | matrix => exact (h _).toWordDef
  | lit i => exact WordDef.word m Γ (varWord i)
  | one d _ ih => exact (WordDef.word m Γ [d]).cat ih
  | two d _ _ ih jh => exact (WordDef.word m Γ [d]).cat (ih.cat jh)
  | three d _ _ _ ih jh kh => exact (WordDef.word m Γ [d]).cat ((ih.cat jh).cat kh)

omit [View] in
theorem Term.read_checks (h : CountedEnv m Γ ρ) (i : Term) :
    Pred m.O Γ (fun y => i.checks (ρ y)) := by
  induction i with
  | name j => exact (h (.name j)).toWordDef.isName
  | arg j => exact (h (.arg j)).form
  | matrix => exact Counted.matrix lengthF (h .matrix)
  | lit j => exact ((WordDef.empty m Γ).eq (WordDef.empty m Γ)).congr (fun _ => by simp [checks])
  | one _ _ ih => exact ih
  | two _ _ _ ih jh => exact ih.and jh
  | three _ _ _ _ ih jh kh => exact ih.and (jh.and kh)

omit [View] in
theorem Hits.bind (ha : Counted m Γ a) {Q : Γ.X → Env m → Prop}
    (k : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {f : Δ.X → Env m},
      CountedEnv m Δ f → Pred m.O Δ (fun y => Q (r y) (f y))) :
    Pred m.O Γ (fun y => ∃ f, Hits s (a y) f ∧ Q y f) := by
  refine (gather (D := Counted m) (fun {_ _ _ _} h e => h.lift e) s.root.subs ha
    (R := fun y _ v => Occurs m.stream v (a y))
    (fun _ _ {_ _} e {_} h => (ha.lift e).factor h)
    (Q := fun y f => (s.root.checks f ∧ s.sep f ∧ s.root.eval f = a y ∧
      ∀ i ∈ s.root.subs, f i = i.eval f) ∧ Q y f) ?_).congr (fun _ => by simp only [Hits,and_assoc])
  intro Δ r e f hf
  have sep : Pred m.O Δ (fun y => s.sep (f y)) := by
    apply test_all s.ne (P := fun y t => f y (.name t.1) ≠ f y (.name t.2))
    exact fun t _ => ((hf (.name t.1)).toWordDef.eq (hf (.name t.2)).toWordDef).neg
  have allEq := test_all s.root.subs (P := fun y i => f y i = i.eval (f y))
    (fun i _ => (hf i).toWordDef.eq (Term.read_eval hf i))
  exact ((Term.read_checks hf _).and
    (sep.and (((Term.read_eval hf _).eq (ha.lift e).toWordDef).and allEq))).and (k e hf)

def Flags (s : Scheme) (w : Term → Bool) (ρ : Env m) :=
  ∀ i ∈ s.root.subs, w i = Names.truth (ρ i = m.R.word [.v])

omit [View] in
theorem Flags.read (h : CountedEnv m Γ ρ) :
    Pred m.O Γ (fun y => Flags s w (ρ y)) := by
  apply test_all s.root.subs (P := fun y i => w i = Names.truth (ρ y i = m.R.word [.v]))
  intro i _
  have v := (h i).toWordDef.eq (WordDef.word m Γ [.v])
  cases w i
  · exact v.neg.congr (fun y => by rw [eq_comm (a:=false),Bool.eq_false_iff,Ne,Names.truth_eq])
  · exact v.congr (fun y => by rw [eq_comm (a:=true),Names.truth_eq])

end
end SIT.Sharp.Recast.Axiom
