import Bound.Ordinary
import Bound.Segmented
import Equiv.MSP

/-! # Returning to the printed language

Proof-level local extraction for H and existence of well-formed graph
representatives for arbitrary functional formulas, even those with
unbounded quantifiers, in the two presentations.
-/

namespace SIT.Parikh
open Semantics Form FragBuss Words
noncomputable section

theorem H_local_derivation (A : Fm)
    (h : Provable Arithmetic.base (imp (OrdinaryH.theory.box A)
      (OrdinaryH.theory.box (OrdinaryH.theory.box A)))) :
    ∃ d, Provable Arithmetic.base (UniformB.replaySentence OrdinaryH.checker A d) := by
  obtain ⟨d,_,e⟩ := H_local_d3_bound A h
  exact ⟨d,(Presentation.h_provable_iff (UniformB.replaySentence_wf ..)).mpr
    (fun R r u σ => (OrdinaryH.FunctionalBound.sat_all R r u σ A d).mp (e R r u σ))⟩

/-- Syntactic requirements on a binary graph using slots 2 and 4. -/
def GraphShape (G : Fm) := G.WF ∧ ∀ i, i ≠ 2 → i ≠ 4 → G.Fresh i

theorem total_closed (t : Graph.Test) {G : Fm} (h : GraphShape G) (i : ℕ) :
    (totalSentence t G).Fresh i := by
  by_cases a : i = 3
  · exact Or.inl a
  by_cases b : i = 2
  · exact Or.inr (Or.inl b)
  refine Or.inr (Or.inr ⟨t.fresh i b a,?_⟩)
  by_cases c : i = 4
  · exact Or.inl c
  exact Or.inr (Or.inr ⟨h.2 i b c,Or.inr
    ⟨by simp [eq,Fresh,Atom.vars,b,c],t.fresh i b a⟩⟩)

def assign (G : Fm) : Fm := all 5 (imp (eq 5 2) (all 6 (imp (eq 6 3) G)))

def finish (G : Fm) : Fm :=
  all 3 (imp (eq 3 4) (FragU.close (assign G).vars (assign G)))

theorem finish_shape {G : Fm} (h : G.WF) : GraphShape (finish G) := by
  have w : (assign G).WF := ⟨trivial,trivial,h⟩
  refine ⟨⟨trivial,FragU.close_wf w _⟩,?_⟩
  intro i a b
  by_cases c : i = 3
  · exact Or.inl c
  refine Or.inr ⟨by simp [eq,Fresh,Atom.vars,c,b],FragU.close_fresh a c _ ?_⟩
  by_cases e : i ∈ (assign G).vars
  · exact Or.inl e
  · exact Or.inr (fresh_of_not_mem_vars e)

variable {D : Type}

/-- Close all the remaining slots, keeping the two arguments in 2 and 4. -/
theorem finish_sat {M : Str D} {G : Fm} {g : D → D → Prop}
    (h : ∀ σ, M.sat σ G ↔ g (σ 5) (σ 6)) : AtGraph M (finish G) g := by
  have u (σ : Val D) : M.sat σ (assign G) ↔ g (σ 2) (σ 3) := by
    simp only [assign,Str.sat,h,eq,Str.atomic,set_self,set_other (by decide : 2 ≠ 5),
      set_other (by decide : 3 ≠ 5),set_other (by decide : 3 ≠ 6),set_other (by decide : 5 ≠ 6)]
    simp
  have v (l : List ℕ) (σ : Val D) : M.sat σ (FragU.close l (assign G)) ↔ g (σ 2) (σ 3) := by
    induction l generalizing σ with
    | nil => exact u _
    | cons i l ih =>
      rw [FragU.close]
      split
      · exact ih _
      rename_i e
      have m := not_or.mp e
      simp only [Str.sat,ih,set_other (Ne.symm m.1),set_other (Ne.symm m.2)]
      exact ⟨fun f => f (σ i),fun f _ => f⟩
  intro σ
  simp only [finish,Str.sat,eq,Str.atomic,v,set_self,set_other (by decide : 4 ≠ 3),
    set_other (by decide : 2 ≠ 3)]
  simp

theorem slot_support (j : ℕ) : FragPresentation.Below 7 (slots j 5 6) := by
  refine ⟨by decide,fun i => ?_⟩
  unfold slots
  split <;> decide

theorem slot_assignment (j : ℕ) (σ : Val D) :
    σ ∘ slots j 5 6 = slots j (σ 5) (σ 6) := by
  funext i
  by_cases e : i = j <;> simp [slots,e]

/-- Every functional graph has a representative in the H statement. -/
theorem H_graph (f : Functional.Formula) (j : ℕ) :
    ∃ G, GraphShape G ∧ ∀ {D : Type} (R : Functional.Ops D), R.Discrete →
      AtGraph R.graphs G (fun a b => R.sat (slots j a b) f) := by
  obtain ⟨G,w,e⟩ := Presentation.compiled f (slot_support j)
  let K := all 7 (imp (.atom (.zero 7)) (all 3 (imp (.atom (.succ 7 3)) G)))
  refine ⟨finish K,finish_shape (G := K) ⟨trivial,trivial,w⟩,?_⟩
  intro D R r
  apply finish_sat
  intro σ
  let τ := set (set σ 7 R.zero) 3 R.one
  have y := e R τ r rfl
  rw [slot_assignment] at y
  have v : R.sat (slots j (τ 5) (τ 6)) f ↔ R.sat (slots j (σ 5) (σ 6)) f := Iff.rfl
  refine Iff.trans ?_ (y.trans v)
  constructor
  · intro l
    exact l R.zero rfl R.one r.succ_zero
  intro l
  simp only [K,Str.sat,Str.atomic,Functional.Ops.graphs,set_self,set_other (by decide : 7 ≠ 3)]
  intro a ha b hb
  subst a
  rw [r.succ_zero] at hb
  subst b
  exact l

def printer : Theory := fun R => R.Basic ∧ FragPresentation.Means R FragLengthGraph.lengthF

theorem printer_of_T {R : Ops D} {i : ℕ} (h : R.Models i) : printer R :=
  ⟨h.toBasic,Sharp.means_length (h.weaken (Nat.zero_le i))⟩

theorem MSP_compilation (f : Formula) (j : ℕ) :
    ∃ G, GraphShape G ∧ Represents printer G f j := by
  obtain ⟨G,w,e⟩ := Presentation.MSP.compiled f (slot_support j)
  refine ⟨finish G,finish_shape w,?_⟩
  intro D R r
  apply finish_sat
  intro σ
  have u := e R σ r.1 r.2
  rw [slot_assignment] at u
  exact u

/-- The same compiled graph works for all successor levels. -/
theorem MSP_graph (f : Formula) (j : ℕ) :
    ∃ G, GraphShape G ∧ ∀ i, Represents (successor i) G f j := by
  obtain ⟨G,w,e⟩ := MSP_compilation f j
  exact ⟨G,w,fun _ {X} R h => e R (printer_of_T h)⟩

/-- Specialise without leaving graph representability as a hypothesis. -/
theorem H_obstruction (f : Functional.Formula) (j : ℕ) (g : SigmaH f)
    (sound : ∀ n b, standard.toOps.sat (slots j (code (kLine n)) b) f →
      b = code (OrdinaryH.theory.box (kLine n))) :
    ∃ G, GraphShape G ∧
      (∀ {D : Type} (R : Functional.Ops D), R.Discrete →
        AtGraph R.graphs G (fun a b => R.sat (slots j a b) f)) ∧
      ¬Provable Arithmetic.base (totalSentence OrdinaryH.checker G) := by
  obtain ⟨G,w,e⟩ := H_graph f j
  exact ⟨G,w,e,H_no_total G f j g (fun R h _ => e R h) sound⟩

theorem T_obstruction (i : ℕ) (f : Formula) (j : ℕ) (g : Sigma f)
    (sound : NamesBox (Rank.PairScan.test i) f j) :
    ∃ G, GraphShape G ∧ (∀ k, Represents (successor k) G f j) ∧
      ¬(FragPositive.T i).Proves (totalSentence (Rank.PairScan.test i) G) := by
  obtain ⟨G,w,e⟩ := MSP_graph f j
  exact ⟨G,w,e,T_no_total i G w.1 f j g (e i) sound⟩

theorem S_obstruction {P : Formula} {t : Graph.Test}
    (e : Blocks.Calibrated P Blocks.S) (h : P.bounded = true)
    (u : Blocks.Reads P t.check) (f : Formula) (j : ℕ)
    (g : Sigma f) (sound : NamesBox t f j) :
    ∃ G, GraphShape G ∧ (∀ k, Represents (successor k) G f j) ∧
      ¬Blocks.Proves Blocks.S (totalSentence t G) ∧
      ∀ i, ¬(FragPositive.T i).Proves (totalSentence t G) := by
  obtain ⟨G,w,v⟩ := MSP_graph f j
  exact ⟨G,w,v,S_no_total e h u g (v 0) sound,
    fun i => T_on_S_no_total i e h u w.1 g (v i) sound⟩

end
end SIT.Parikh
