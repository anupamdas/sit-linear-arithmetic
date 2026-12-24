import Blocks.Direct

/-!
# Whole-word parser

One directory over the entire printed proof. There is no block
partition, no end mask and no restriction on earlier premises. The
common parser is used at origin zero, so the local premise check
admits every earlier position. Tape zero of the common interface is
wired to the constant zero. It has no corresponding input variable.
-/
namespace Blocks.Parser
open SIT SIT.FragBuss SIT.Semantics SIT.FragPresentation SIT.FragLengthGraph
variable {L : Language}

def Input.finalLine (x : Input L) (n : L.N) :=
  L.inside x.p n fun i => L.both (L.eq (L.succ i) n)
    (L.inside x.p i fun j => L.both (x.line ⟨j,i⟩) (Span.spells (L := L) ⟨j,i⟩ x.p x.a))

def Input.flat (x : Input L) (U : Theory) :=
  L.someBit x.p fun n =>
    L.allOf [L.hasLength x.p n,L.le (L.num 3) n,
      x.sizeLimits U n,x.finalLine n,
      L.before x.p n (fun i => L.up x.p (L.num 13) (L.nibble x.p i)),
      L.someBit x.p fun h => L.someBit x.p fun g => L.someBit x.p fun d =>
        Region.ok ⟨x,L.zero,n,h,g,d⟩ U]

namespace Scope
variable {D : Type} {R : Ops D} {e : Scope R}

theorem finalLine {x₀ : Input written} {x₁ : Input (model R)} (x : e.Block x₀ x₁)
    {n₀ : Term} {n₁ : D} (n : e.Num n₀ n₁) :
    e.BoolQ (Input.finalLine x₀ n₀) (Input.finalLine x₁ n₁) := by
  unfold Input.finalLine
  refine inside x.p n ?_
  intro d1
  refine both (eq (succ (arg e d1)) (n.lift d1)) ?_
  refine inside ((x.lift d1).p) (arg e d1) ?_
  intro d2
  refine both ?_ ?_
  · exact line ((x.lift d1).lift d2) (span (arg (e.enter d1) d2) ((arg e d1).lift d2))
  exact spells (span (arg (e.enter d1) d2) ((arg e d1).lift d2))
    (((x.lift d1).lift d2).p) (((x.lift d1).lift d2).a)

theorem flat {x₀ : Input written} {x₁ : Input (model R)} (x : e.Block x₀ x₁)
    (U : Theory) : e.BoolQ (Input.flat x₀ U) (Input.flat x₁ U) := by
  unfold Input.flat
  refine someBit x.p ?_
  intro d1
  let y := x.lift d1
  let n := arg e d1
  refine both (hasLength y.p n) (both (le (num _ 3) n)
    (both (sizeLimits y U n) (both (finalLine y n) (both ?_ (both ?_ (tt _))))))
  · refine before y.p n ?_
    intro d2
    refine up (y.lift d2).p (num _ 13) ?_
    intro d3
    exact nibble ((y.lift d2).lift d3).p ((arg _ d2).lift d3) (arg _ d3)
  refine someBit y.p ?_
  intro d2
  refine someBit (y.lift d2).p ?_
  intro d3
  refine someBit ((y.lift d2).lift d3).p ?_
  intro d4
  exact ok (area (((y.lift d2).lift d3).lift d4) (zero _) (((n.lift d2).lift d3).lift d4)
    (((arg _ d2).lift d3).lift d4) ((arg _ d3).lift d4) (arg _ d4)) U

end Scope
namespace Flat
variable (U : Theory) {D : Type}

def count := U.count-1

def vars : Input written := ⟨Term.var 0,Term.var 1,
  fun i => if 0 < i ∧ i < U.count then Term.var (i+1) else Term.zero⟩

def values (R : Ops D) (σ : Val D) : Input (model R) := ⟨σ 0,σ 1,
  fun i => if 0 < i ∧ i < U.count then σ (i+1) else R.zero⟩

def checker := scheme (count U) ((vars U).flat U)
def functional := (checker U).formula
theorem bounded : (functional U).bounded = true := (checker U).bounded

noncomputable def printed := Classical.choose (checker U).presentation
theorem reads : Reads (functional U) (printed U).check :=
  Classical.choose_spec (checker U).presentation

noncomputable abbrev box := Blocks.B (printed U)
noncomputable abbrev consistency := Blocks.Con (box U)
noncomputable abbrev goal := Blocks.sit (box U)

theorem initial (R : Ops D) (σ : Val D) :
    (Scope.mk (count U+2) σ : Scope R).Block (vars U) (values U R σ) := by
  have v (i : Nat) (hi : i < count U+2) :
      (Scope.mk (count U+2) σ : Scope R).Num (.var i) (σ i) := by
    refine ⟨?_,rfl⟩
    intro j hj
    change count U+2 ≤ j at hj
    simp [Term.omits,show j ≠ i by omega]
  refine ⟨v 0 (by omega),v 1 (by omega),?_⟩
  intro i
  by_cases h : 0 < i ∧ i < U.count
  · simp only [vars,values,if_pos h]
    exact v (i+1) (by unfold count; omega)
  · simp only [vars,values,if_neg h]
    exact Scope.zero _

def Accepts (R : Ops D) (p a : D) (σ : Val D) :=
  Varies R (pair p a) σ (count U) ∧ (values U R σ).flat U

theorem checks (R : Ops D) (p a : D) (σ : Val D) :
    (checker U).Checks R p a σ ↔ Accepts U R p a σ :=
  and_congr Iff.rfl (Scope.flat (initial U R σ) U)

theorem functional_iff (R : Ops D) (p a : D) :
    R.sat (pair p a) (functional U) ↔ ∃ σ, Accepts U R p a σ :=
  (checker U).tests.trans (exists_congr (checks U R p a))

theorem box_in_domain {R : Ops D} (W : Domain R) (b : R.Basic) (h : Means W.ops lengthF)
    (l : W.Lengths) (a : Fm) (σ : Val W.El) :
    W.ops.graphs.sat σ (box U a) ↔ ∃ p τ, W.mem p ∧ (∀ i, W.mem (τ i)) ∧
      Accepts U R p ((Ground.canon b).emb (Words.code a)) τ := by
  rw [show box U a = B (printed U) a from rfl, W.box_iff (s := checker U) b h l (reads U)]
  simp only [checks]

end Flat
end Blocks.Parser

