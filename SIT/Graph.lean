import SIT.Canonical
import SIT.Least
import SIT.Bounded
import SIT.Reduction

namespace SIT.Graph
open Semantics Form DSL Arithmetic

structure Computation (f : Nat → Nat) where
  cert : Nat → Nat → Nat → Prop
  formula : Nat → B
  vars : ∀ i, (i = 2 ∨ i = 8) → ∀ j ∈ (formula i).vars, j = 4 ∨ j = i ∨ j = 6
  eval : ∀ i, (i = 2 ∨ i = 8) → ∀ τ : Arithmetic.Val, (formula i).eval τ ↔ cert (τ 4) (τ i) (τ 6)
  total : ∀ n, ∃ t, cert n (f n) t
  unique : ∀ n z t, cert n z t → z = f n

namespace Computation
variable {f : Nat → Nat} (c : Computation f)
def test (i _j : Nat) := (c.formula i).compile

theorem spec : Least.Spec c.test c.cert f where
  wf i _ _ _ := (c.formula i).wf
  fresh i _ hi hj k hk hx ht := by
    subst hj
    apply B.fresh
    intro h
    exact (c.vars i hi k h).elim hk (fun e => e.elim hx ht)
  agree i j hi hj := by
    subst j
    intro D M s σ n z t hn hz ht
    let τ : Arithmetic.Val := fun k => if k = 4 then n else if k = i then z else t
    have hn' : τ 4 = n := by simp [τ]
    have hz' : τ i = z := by rcases hi with rfl|rfl <;> simp [τ]
    have ht' : τ 6 = t := by rcases hi with rfl|rfl <;> simp [τ]
    have hag : ∀ j ∈ (c.formula i).vars, σ j = s.emb (τ j) := by
      intro k hk
      rcases c.vars i hi k hk with rfl | rfl | rfl
      · rw [hn',hn]
      · rw [hz',hz]
      · rw [ht',ht]
    rw [test, B.correct _ s σ τ hag, c.eval i hi, hn',hz',ht']
  total := c.total
  unique := c.unique

def formulaGraph := Least.graph c.test

theorem represents (n : Nat) :
    Provable base (imp (Numeral.num 4 n)
      (iff c.formulaGraph (Numeral.num 2 (f n)))) := by
  apply Canon.complete
  · exact ⟨Numeral.wf _ _, Least.graphWF c.spec, Numeral.wf _ _⟩
  intro D nd M hb _ σ
  let s := standard hb
  simp only [Str.sat, s.num_iff]
  intro hn
  exact Least.sat_iff c.spec s σ n hn

end Computation

/-- A checker formula in the relational language. -/
structure Test where
  check : Fm
  wf : check.WF
  fresh : ∀ i, i ≠ 2 → i ≠ 3 → check.Fresh i

def presentation {f : Nat → Nat} (c : Computation f) (t : Test) :
    Reduction.Presentation where
  check := t.check
  graph := c.formulaGraph
  checkWF := t.wf
  checkFresh := t.fresh
  graphWF := Least.graphWF c.spec
  graphFresh := fun i hi ho => Least.graphFresh c.spec i ho hi

end SIT.Graph
