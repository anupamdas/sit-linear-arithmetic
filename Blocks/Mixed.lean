import Blocks.Relative

/-!
# One-instance mixed replay suffices

The two arithmetic assertions B and JBox have the same ordinary proof
checker. JBox interprets the assertion inside a smaller model. The
conclusion of the theorem is about B at both occurrences in SIT.
Only the forward diagonal implication and C → G have to be boxed.
-/
namespace Blocks
open SIT SIT.Form SIT.Semantics SIT.FragBuss SIT.FragLengthGraph SIT.FragModal
open Cut

variable {i : Nat} {a : Fm} {f : Formula} {t : Graph.Test}

theorem T_iff (i : Nat) (hw : a.WF) :
    Proves (T i) a ↔ ∀ {D : Type} (R : Ops D), R.Models i → R.graphs.Valid a :=
  FragPresentation.provable_iff FragU.cleanLength
    (fun _ h => Sharp.means_length (h.weaken (Nat.zero_le _))) hw

theorem T_extends (i : Nat) (hw : a.WF) (p : Proves S a) : Proves (T i) a :=
  (T_iff i hw).mpr fun _ h => sound (T_models_S (h.weaken (Nat.zero_le i))) p

theorem T_up (i : Nat) (hw : a.WF) (p : Proves (T 0) a) : Proves (T i) a :=
  (T_iff i hw).mpr fun R h => (T_iff _ hw).mp p R (h.weaken (Nat.zero_le i))

theorem S_interprets {a : Fm} (i : Nat) (hw : a.WF) (hc : ∀ k, a.Fresh k)
    (p : Proves (T i) a) : Proves S (rel a) := by
  apply Blocks.complete (rel_wf _ hw)
  intro D _ M hm
  obtain ⟨R,rfl,b,hl,h⟩ := Blocks.expansion.mp hm
  exact rel_valid b h hl hw hc (valid_T b h i p)

abbrev g (t : Graph.Test) := G (jtest t)

def common : Theory := ⟨noInd,base,base_good,FragPresentation.base_mem lengthF⟩

theorem diagonal_S (t : Graph.Test) :
    Proves S (iff (G t) (imp (B t (G t)) bot)) :=
  Only.proof (b := []) (fun _ h => by cases h) (FragModal.fixed_point common t)

theorem diag_forward (t : Graph.Test) :
    Proves S (imp (g t) (imp (JBox t (g t)) bot)) := by
  refine Blocks.complete (a := imp (g t) (imp (JBox t (g t)) bot))
    ⟨G_wf _,B_wf _ _,trivial⟩ ?_
  intro D _ M hm σ
  exact (sound hm (diagonal_S (jtest t)) σ).mp

def Distribution (t : Graph.Test) : Prop :=
  ∀ a c : Fm, Proves (T 0) (imp (B t (imp a c)) (imp (B t a) (B t c)))

def Necessitation (t : Graph.Test) : Prop :=
  ∀ a : Fm, a.WF → Proves S a → Proves (T 0) (B t a)

def MixedAt (t : Graph.Test) (a : Fm) :=
  Proves (T 0) (imp (B t a) (B t (JBox t a)))

theorem Reads.necessitation (reads : Reads f t.check) (hb : f.bounded = true)
    (ok : ∀ a, a.WF → Proves S a → truth (B t a)) : Necessitation t :=
  fun a w p => T_extends 0 (B_wf _ _) (reads.reflect hb (ok a w p))

theorem distribution_valid (d : Distribution t) {D : Type} {R : Ops D} (m : R.Models 0)
    (σ : Val D) (a c : Fm) :
    R.graphs.sat σ (B t (imp a c)) → R.graphs.sat σ (B t a) → R.graphs.sat σ (B t c) :=
  (T_iff 0 (a := imp (B t (imp a c)) (imp (B t a) (B t c)))
    ⟨B_wf _ _,B_wf _ _,B_wf _ _⟩).mp (d a c) R m σ

theorem box_valid {D : Type} {R : Ops D} (m : R.Models 0) (σ : Val D) (a : Fm)
    (p : Proves (T 0) (B t a)) : R.graphs.sat σ (B t a) :=
  (T_iff 0 (B_wf t a)).mp p R m σ

theorem mixed_valid {D : Type} {R : Ops D} (m : R.Models 0) (σ : Val D)
    (p : MixedAt t a) : R.graphs.sat σ (B t a) → R.graphs.sat σ (B t (JBox t a)) :=
  (T_iff 0 (a := imp (B t a) (B t (JBox t a))) ⟨B_wf _ _,B_wf _ _⟩).mp p R m σ

/-- No double relativization and no modal completeness theorem are needed. -/
theorem clash (n : Necessitation t) (d : Distribution t) (r : MixedAt t (g t)) :
    Proves (T 0) (imp (B t (g t)) (B t bot)) := by
  apply (T_iff 0 (a := imp (B t (g t)) (B t bot)) ⟨B_wf _ _,B_wf _ _⟩).mpr
  intro D R m σ hp
  have fwd := box_valid (t := t) m σ _ (n (imp (g t) (imp (JBox t (g t)) bot)) ⟨G_wf _,B_wf _ _,trivial⟩ (diag_forward t))
  exact distribution_valid d m σ (JBox t (g t)) bot (distribution_valid d m σ (g t) (imp (JBox t (g t)) bot) fwd hp)
    (mixed_valid m σ r hp)

theorem reflect_clash (reads : Reads f t.check) (hb : f.bounded = true)
    (di : Proves S (iff a (imp (JBox t a) bot))) (w : a.WF)
    (p : Proves (T 0) (imp (B t a) (B t bot))) :
    Proves S (imp (Con (B t)) a) := by
  refine Blocks.complete (a := imp (Con (B t)) a) ⟨B_wf _ _,w⟩ ?_
  intro D _ M hm σ hc
  obtain ⟨R,rfl,b,l,h⟩ := Blocks.expansion.mp hm
  apply (sound hm di σ).mpr
  intro hj
  let τ : Val (inner b h).El := fun _ => (inner b h).ops.zero
  have arg := (jbox_iff b h l t a σ τ).mp hj
  have bad := valid_T b h 0 p τ arg
  exact (hc (upwards b h l reads hb bot σ ((jbox_iff b h l t bot σ τ).mpr bad))).elim

theorem sit_wf (t : Graph.Test) : (sit (B t)).WF := ⟨B_wf _ _,B_wf _ _⟩

theorem mixed_sit (reads : Reads f t.check) (hb : f.bounded = true)
    (n : Necessitation t) (d : Distribution t) (r : MixedAt t (g t)) (i : Nat) :
    Proves (T i) (sit (B t)) := by
  have q := clash n d r
  have u := reflect_clash (a := g t) reads hb (diagonal_S (jtest t)) (G_wf _) q
  apply T_up i (sit_wf _)
  apply (T_iff _ (sit_wf _)).mpr
  intro D R m σ hc hp
  have fwd := box_valid (t := t) m σ _ (n (imp (Con (B t)) (g t)) ⟨B_wf _ _,G_wf _⟩ u)
  have gp := distribution_valid d m σ (Con (B t)) (g t) fwd hp
  exact hc ((T_iff 0 (a := imp (B t (g t)) (B t bot))
    ⟨B_wf _ _,B_wf _ _⟩).mp q R m σ gp)

theorem mixed_d3 (reads : Reads f t.check) (hb : f.bounded = true)
    (n : Necessitation t) (d : Distribution t) (r : MixedAt t a) (i : Nat) :
    Proves (T i) (d3 (B t) a) := by
  have hw : (d3 (B t) a).WF := ⟨B_wf _ _,B_wf _ _⟩
  apply T_up i hw
  apply (T_iff _ hw).mpr
  intro D R m σ hp
  have e := box_valid (t := t) m σ _ (n (imp (JBox t a) (B t a)) ⟨B_wf _ _,B_wf _ _⟩ (JBox_out reads hb a))
  exact distribution_valid d m σ (JBox t a) (B t a) e (mixed_valid m σ r hp)

end Blocks

