import SIT.Marking
import SIT.CodeCheck

/-!
# Preservation of the ordinary Hilbert proof rules by marking

Fixed inspection depth 8 handles every logical and induction scheme
in the actual calculus. The depth is enlarged by a constant for the
finite base and the fixed target. Free occurrences, bound occurrences
and order of variable indices are untouched in each inspected pattern.
-/

namespace SIT.Marking
open Replay Form Checker Words

variable {b p r : List Fm} {a z : Fm}

/-- Pattern holes indexed directly by formula. This is only used to
state a lemma about literal equality of finitely many subformulas. -/
private def v (a : Fm) : Form Fm := hole a 0

private def fill (t : Form Fm) : Fm := t.subst (fun x _ => x)

private def filled (b : List Fm) (z : Fm) (p : List Fm) (t : Form Fm) : Fm :=
  t.subst (fun x _ => prune (marks (depth b z) p) x)

private theorem preserve (b : List Fm) (z : Fm) (p : List Fm)
    (t : Form Fm) (h : fill t ∈ p) (ht : height t ≤ 8) (ha : Ax b Empty (filled b z p t)) :
    Ax b Empty (prune (marks (depth b z) p) (fill t)) := by
  have he : prune (marks (depth b z) p) (fill t) = filled b z p t :=
    prune_pattern t _ (root 0 h) (by unfold depth; omega)
  rwa [he]

private def inductionPattern (B : Fm) : Form Fm :=
  imp (conj (all 0 (imp (.atom (.zero 0)) (v B)))
    (all 1 (imp (all 0 (imp (Form.eq 0 1) (v B)))
      (all 0 (imp (.atom (.succ 1 0)) (v B))))))
    (all 0 (v B))

theorem base_height (h : a ∈ b) : height a ≤ (b.map height).sum := by
  induction b with
  | nil => simp at h
  | cons u b ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem prune_ax (z : Fm) (h : a ∈ p) (ha : Ax b Empty a) :
    Ax b Empty (prune (marks (depth b z) p) a) := by
  let f := prune (marks (depth b z) p)
  cases ha with
  | k A B =>
    exact preserve b z p (imp (v A) (imp (v B) (v A))) h
      (by simp only [height,v]; decide) (.k (f A) (f B))
  | s A B C =>
    exact preserve b z p (imp (imp (v A) (imp (v B) (v C)))
      (imp (imp (v A) (v B)) (imp (v A) (v C)))) h
      (by simp only [height,v]; decide) (.s (f A) (f B) (f C))
  | cl A B =>
    exact preserve b z p (imp (imp (neg (v A)) (neg (v B))) (imp (v B) (v A))) h
      (by simp only [height,v]; decide) (.cl (f A) (f B))
  | iL A B =>
    exact preserve b z p (imp (iff (v A) (v B)) (imp (v A) (v B))) h
      (by simp only [height,v]; decide) (.iL (f A) (f B))
  | iR A B =>
    exact preserve b z p (imp (iff (v A) (v B)) (imp (v B) (v A))) h
      (by simp only [height,v]; decide) (.iR (f A) (f B))
  | iI A B =>
    exact preserve b z p (imp (imp (v A) (v B))
      (imp (imp (v B) (v A)) (iff (v A) (v B)))) h
      (by simp only [height,v]; decide) (.iI (f A) (f B))
  | dist x A B =>
    exact preserve b z p (imp (all x (imp (v A) (v B)))
      (imp (all x (v A)) (all x (v B)))) h
      (by simp only [height,v]; decide) (.dist x (f A) (f B))
  | t x A =>
    exact preserve b z p (imp (all x (v A)) (v A)) h
      (by simp only [height,v]; decide) (.t x (f A))
  | four x A =>
    exact preserve b z p (imp (all x (v A)) (all x (all x (v A)))) h
      (by simp only [height,v]; decide) (.four x (f A))
  | comm x y A =>
    exact preserve b z p (imp (all x (all y (v A))) (all y (all x (v A)))) h
      (by simp only [height,v]; decide) (.comm x y (f A))
  | five x A =>
    exact preserve b z p (imp (neg (all x (v A))) (all x (neg (all x (v A))))) h
      (by simp only [height,v]; decide) (.five x (f A))
  | eqRefl x =>
    exact preserve b z p (Form.eq x x) h (by simp only [height,Form.eq]; decide) (.eqRefl x)
  | eqSymm x y =>
    exact preserve b z p (imp (Form.eq x y) (Form.eq y x)) h
      (by simp only [height,Form.eq]; decide) (.eqSymm x y)
  | eqTrans x y w =>
    exact preserve b z p (imp (Form.eq x y) (imp (Form.eq y w) (Form.eq x w))) h
      (by simp only [height,Form.eq]; decide) (.eqTrans x y w)
  | den x y hxy =>
    exact preserve b z p (ex x (Form.eq x y)) h
      (by simp only [height,Form.eq,ex]; decide) (.den x y hxy)
  | ax12 x y A =>
    exact preserve b z p (imp (Form.eq x y)
      (imp (all y (v A)) (all x (imp (Form.eq x y) (v A))))) h
      (by simp only [height,Form.eq,v]; decide) (.ax12 x y (f A))
  | congr c x y =>
    exact preserve b z p (imp (Form.eq x y) (imp (atom (c.fill x)) (atom (c.fill y)))) h
      (by simp only [height,Form.eq]; decide) (.congr c x y)
  | holeCong i => cases i
  | atomVac a x hx =>
    exact preserve b z p (imp (atom a) (all x (atom a))) h
      (by simp only [height]; decide) (.atomVac a x hx)
  | holeVac i => cases i
  | bd x y A hxy =>
    exact preserve b z p (iff (Form.bd x y (v A)) (all x (imp (atom (.le x y)) (v A)))) h
      (by simp only [height,v]; decide) (.bd x y (f A) hxy)
  | basic A hA =>
    have hh := base_height hA
    rw [embed_empty] at h ⊢
    rw [prune_fixed h (by unfold depth; omega)]
    simpa using (Ax.basic (P := Empty) A hA)
  | ind A hb hf =>
    rw [embed_empty] at h ⊢
    have hbd : (f A).bounded = true := prune_bounded _ hb
    have hfr : 1 ∉ (f A).vars := prune_absent _ (by decide) hf
    have ia : Ax b Empty (f A).inductionAx := by
      simpa using (Ax.ind (P := Empty) (b := b) (f A) hbd hfr)
    exact preserve b z p (inductionPattern A) h
      (by simp only [height,inductionPattern,conj,Form.eq,v]; decide) ia

theorem prune_checkAx (z : Fm) (h : a ∈ p) (ha : checkAx b a = true) :
    checkAx b (prune (marks (depth b z) p) a) = true :=
  checkAx_complete (prune_ax z h (checkAx_sound ha))

theorem prune_step (z : Fm) (incl : ∀ x ∈ r, x ∈ p) (ha : a ∈ p)
    (step : Step (H b Empty) r a) :
    Step (H b Empty) (r.map (prune (marks (depth b z) p))) (prune (marks (depth b z) p) a) := by
  let m := marks (depth b z) p
  cases step with
  | ax h => exact .ax (prune_ax z ha h)
  | @mp A _ hA hab =>
    have h : imp A a ∈ r := hab
    have h' := List.mem_map_of_mem (f := prune m) h
    have hm : imp A a ∈ m := root _ (incl _ h)
    rw [prune,if_pos hm] at h'
    exact .mp (a := prune m A) (List.mem_map_of_mem hA) h'
  | @gen A x hA =>
    have hm : all x A ∈ marks (depth b z) p := root _ ha
    change Step _ _ (prune _ (all x A))
    rw [prune,if_pos hm]
    exact .gen x (List.mem_map_of_mem hA)

/-- A single marking list for the entire proof. Later marks can thus affect
the pruned version of an earlier line, yet never spoil its justification. -/
theorem prune_derivation (z : Fm) (incl : ∀ x ∈ r, x ∈ p)
    (hd : Derivation (H b Empty) [] r) :
    Derivation (H b Empty) [] (r.map (prune (marks (depth b z) p))) := by
  induction hd with
  | nil => exact .nil
  | @snoc r a _ step ih =>
    have subset : ∀ x ∈ r, x ∈ p := fun x h => incl x (List.mem_append_left _ h)
    rw [List.map_append,List.map_singleton]
    apply (ih subset).snoc
    rw [List.nil_append] at step ⊢
    exact prune_step z subset (incl _ (by simp)) step

def simplified (b : List Fm) (a : Fm) (p : List Fm) : List Fm :=
  p.map (prune (marks (depth b a) p))

theorem prune_proof (h : checkProof b p a = true) :
    checkProof b (simplified b a p) a = true := by
  obtain ⟨r,rfl,hd⟩ := checkProof_iff.mp h
  refine checkProof_iff.mpr ⟨r.map (prune (marks (depth b a) (r ++ [a]))),?_,prune_derivation a (fun _ => id) hd⟩
  rw [simplified,List.map_append,List.map_singleton,prune_final]

theorem simplified_cost (b : List Fm) (a : Fm) (p : List Fm) :
    cost weight (simplified b a p) ≤ 2 * cost weight p := by
  rw [simplified]
  generalize marks (depth b a) p = m
  induction p with
  | nil => exact Nat.le_refl _
  | cons x p ih =>
    simp only [List.map_cons,cost,weight]
    rw [Nat.mul_add]
    exact Nat.add_le_add (by have := prune_len m x; omega) ih

theorem retained_word_length (d : Nat) (p : List Fm) :
    (proofWord (retained d p)).length ≤ (d+2) * (proofWord p).length := by
  simpa only [proofWord_length,Bound.cost_eq] using budget d p

theorem prune_codes (h : checkProof b p a = true) :
    checkCode b (proofCode (simplified b a p)) (code a) = true ∧
      proofCode (simplified b a p) < (proofCode p + 2) ^ 3 ∧
      proofCode (retained (depth b a) p) < (proofCode p + 2) ^ (depth b a + 3) := by
  have hp : 0 < cost weight p := by
    obtain ⟨r,rfl,_⟩ := checkProof_iff.mp h
    rw [cost_append,cost_single,weight]
    omega
  rw [checkCode_encode]
  exact ⟨prune_proof h,Bound.proofCode_affine (n := 0) (c := 2) hp (simplified_cost b a p),
    Bound.proofCode_affine (n := 0) (c := depth b a + 2) hp (budget _ _)⟩

end SIT.Marking
