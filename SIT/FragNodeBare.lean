import SIT.FragNodeStore

/-!
# Simultaneous availability of all literal descriptions

First construct the table alone. No axiom- or proof-emission premise
is needed. Existence is in an arbitrary positive model, with an explicit
standard exponent independent of the model and of the proof.
-/
namespace SIT.FragNode.Pass
open FragTable FragDef FragBuss FragCheck FragLengthGraph FragPresentation
open FragScan.Grammar (tallies)
open Words
noncomputable section
variable {m : Model} {n : m.D} {p a : m.R.Word} {d i : Nat} {W : List Nat}

def Full (W : List Nat) (d : Nat) (n : m.D) (p t : m.R.Word) :=
  m.stream.checked (row W d m n p) t ∧
    ∀ a, tree.marked m n p (depth d + 1) a ↔ ∃ b, m.stream.lookup t a b

theorem marked_form {e : Nat} (h : good i p) (mark : tree.marked m n p e a) :
    tallies.form m a := by
  obtain ⟨s,_,r,u,seg,re⟩ := mark
  exact FragScan.Grammar.Tallies.reach_form (h.2 r u seg).1 re

theorem reserve_cost {t b : m.R.Word} (h : row W d m n p t a b)
    {C : Nat} (hc : cost W ≤ C) :
    m.M.le b.scale (power m (FragTable.weight m a) C) := by
  have le : m.M.le a.scale (FragTable.weight m a) :=
    m.R.le_mul_of_pos_right _ ((m.R.lt_emb 0 16).mpr (by decide))
  have l : m.M.le (power m a.scale (cost W)) (power m a.scale C) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hc
    rw [power_add]
    have v := m.R.mul_le_mul_left (power m a.scale (cost W)) (power_ge_one (word_one a) j)
    rwa [m.R.mul_one] at v
  exact m.R.trans h.2 (m.R.trans l (power_mono le C))

def bare (W : List Nat) (d : Nat) : Spec where
  row := row W d
  aux _ _ _ _ _ := True

theorem bare_def (m : Model) (W : List Nat) (d : Nat) : (bare W d).Defined m :=
  ⟨fun hn hp ht ha hb => (row_def W d hn hp ht ha hb).yes,
   fun _ hp _ _ => (hp.eq hp).yes.congr (by simp [bare])⟩

theorem bare_step (d : Nat) (W : List Nat) (n : m.D) (h : good i p) :
    LocalStep tree (depth d) (cost W) (bare W d) m n p := by
  intro a t q mark state ready
  have f := marked_form h mark
  obtain ⟨b,eb,rule⟩ := build_row (n := n) (p := p) (W := W) (d := d) state.1 f ready
  refine ⟨b,q,⟨f.1.1.clean,f.1.1.ne⟩,eb,rule,trivial,reserve_cost (W := W) (d := d) rule (Nat.le_refl _),?_⟩
  have ha := m.R.trans (word_one a)
    (m.R.le_mul_of_pos_right a.scale ((m.R.lt_emb 0 16).mpr (by decide)))
  have e := m.R.mul_le_mul_left q.scale (power_ge_one ha (cost W + 3))
  rwa [m.R.mul_one] at e

theorem descriptions (W : List Nat) (d : Nat) (h : good i p)
    (budget : m.M.le (cap (depth d) (cost W) m p) n) :
    ∃ t : m.R.Word, m.M.le t.scale n ∧ Full W d n p t := by
  obtain ⟨t,ht,_,_,chk,all,_⟩ := FragTable.build (tallies.tree_defined m)
    (bare_def m W d) budget trivial (bare_step d W n h)
  exact ⟨t,ht,chk,all⟩

/-- This theorem includes nonstandard proofs, nonstandard formula
lengths and nonstandard names. The true cap is the input scale raised
to degree (depth d) (cost W). The final +1 pays for the sentinel. -/
theorem literal_table (W : List Nat) (d : Nat)
    {D : Type} {R : Ops D} (H : R.Models i) (hi : 1 ≤ i)
    {p a : H.ring.Word} (h : (FragModal.Replay.stream H hi).accept
      (FragPositive.table H hi) p a) :
    let m := FragPositive.words H hi
    let k := degree (depth d) (cost W)
    let n := power m p.scale k
    ∃ t : m.R.Word, m.M.le t.code (power m (m.R.addFn p.code (m.R.emb 2)) (k+1)) ∧
      Full W d n p t := by
  let m := FragPositive.words H hi
  have hgood : good i (m := m) p := by
    unfold good labels m FragPositive.words
    rw [FragU.Checker.labels_eq H hi FragU.cleanLength (FragPositive.length_meaning H hi)]
    exact h.1
  obtain ⟨t,ht,e⟩ := descriptions W d hgood (m.R.refl _)
  exact ⟨t,FragModal.Replay.code_bound (m := H.toGraphModel) (p := p) _ ht,e⟩
end
end SIT.FragNode.Pass
