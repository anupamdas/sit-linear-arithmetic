import SIT.FragRank
import SIT.FragCheck
import SIT.Pruning

/-!
# Pruning for arbitrary ranks of the induction matrix

All ordinary proofs use the prefix words and literal marking sets already
used for H. The new ingredient is simultaneous preservation of all
positive and negative rank tests. The proof transformation itself is
independent of the rank and its bound on distinct retained words is
unchanged.
-/

namespace SIT.FragCalc.Pruning
open Replay Form Words FragRank FragCheck
open Marking (prune fallback marks root height depth prune_fixed prune_pattern
  prune_absent prune_bounded prune_final base_height simplified simplified_cost
  retained budget)

variable {b p r : List Fm} {a z : Fm} {ι : Fm → Bool} {i : Nat}

theorem prune_wf (m : List Fm) (ha : a.WF) : (prune m a).WF := by
  induction a with
  | hole i => cases i
  | atom => rw [prune]; split <;> trivial
  | neg _ ih | all _ _ ih =>
    rw [prune]; split
    · exact ih ha
    · trivial
  | imp _ _ ih jh | iff _ _ ih jh =>
    rw [prune]; split
    · exact ⟨ih ha.1,jh ha.2⟩
    · trivial
  | bd _ _ _ ih =>
    rw [prune]; split
    · exact ⟨ha.1,ih ha.2⟩
    · trivial

/-- Both coordinates are needed, since every negation switches polarity. -/
theorem prune_ranks (m : List Fm) (a : Fm) :
    (ranks (prune m a)).pos ≤ (ranks a).pos ∧
    (ranks (prune m a)).neg ≤ (ranks a).neg := by
  have botRank : ranks fallback = Ranks.atom := rfl
  induction a with
  | hole i => cases i
  | _ =>
    rw [prune]; split
    · simp only [ranks, Ranks.equiv, Ranks.arrow, Ranks.flip, Ranks.join,
        Ranks.univ, Ranks.atom]
      omega
    · rw [botRank]
      exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem prune_test (m : List Fm) (ha : test i a = true) :
    test i (prune m a) = true :=
  test_iff.mpr ⟨prune_bounded m (test_iff.mp ha).1,
    Nat.le_trans (prune_ranks m a).1 (test_iff.mp ha).2⟩

theorem prune_dual (m : List Fm) (ha : dual i a = true) :
    dual i (prune m a) = true :=
  dual_iff.mpr ⟨prune_bounded m (dual_iff.mp ha).1,
    Nat.le_trans (prune_ranks m a).2 (dual_iff.mp ha).2⟩

/-- A single marking passes every structural certificate used at rank i. -/
theorem positive (m : List Fm) (a : Fm) :
    (a.WF → (prune m a).WF) ∧
    (1 ∉ a.vars → 1 ∉ (prune m a).vars) ∧
    (a.bounded = true → (prune m a).bounded = true) ∧
    (∀ i, test i a = true → test i (prune m a) = true) ∧
    (∀ i, dual i a = true → dual i (prune m a) = true) :=
  ⟨prune_wf m,prune_absent m (by decide),prune_bounded m,
    fun _ => prune_test m,fun _ => prune_dual m⟩

def Preserved (ι : Fm → Bool) : Prop :=
  ∀ (m : List Fm) (a : Fm), ι a = true → ι (prune m a) = true

theorem test_preserved (i : Nat) : Preserved (test i) := fun m _ => prune_test m
theorem dual_preserved (i : Nat) : Preserved (dual i) := fun m _ => prune_dual m

/-- Additional marks are harmless when the induction test is preserved
    for that specific set of marks. -/
def CoversMarks (d : Nat) (p m : List Fm) := ∀ a ∈ marks d p, a ∈ m

variable {d k : Nat} {m : List Fm}
open Marking (marks_mono children next)

theorem CoversMarks.pattern (cover : CoversMarks d p m) {P : Type} (t : Form P) (f : P → Nat → Fm)
    {k : Nat} (h : t.subst f ∈ marks k p) (ht : k + height t ≤ d) :
    prune m (t.subst f) = t.subst (fun i x => prune m (f i x)) := by
  induction t generalizing k with
  | atom =>
    exact (if_pos (cover _ (marks_mono h (by omega))) :
      (if _ ∈ m then _ else fallback) = _)
  | hole => rfl
  | neg a ih | all _ a ih | bd _ _ a ih =>
    have h' := next h (c := a.subst f) (by simp [subst,children])
    simp only [height] at ht
    simp only [subst] at h ⊢
    rw [prune, if_pos (cover _ (marks_mono h (by omega))), ih h' (by omega)]
  | imp a b ia ib | iff a b ia ib =>
    have ha := next h (c := a.subst f) (by simp [subst,children])
    have hb := next h (c := b.subst f) (by simp [subst,children])
    simp only [height] at ht
    simp only [subst] at h ⊢
    rw [prune, if_pos (cover _ (marks_mono h (by omega))), ia ha (by omega), ib hb (by omega)]

theorem CoversMarks.fixed (cover : CoversMarks d p m) (h : a ∈ p) (ht : height a ≤ d) : prune m a = a := by
  have e : ∀ f : Empty → Nat → Fm, a.subst f = a := by
    intro f
    clear h ht
    induction a with
    | hole i => cases i
    | _ => simp_all [subst]
  have h' := cover.pattern a (fun i _ => nomatch i) (root 0 (by rw [e]; exact h))
    (by omega)
  rwa [e,e] at h'

/-- Pattern holes indexed directly by formula. This is only used to
state a lemma about literal equality of finitely many subformulas. -/
private def v (a : Fm) : Form Fm := hole a 0

private def fill (t : Form Fm) : Fm := t.subst (fun x _ => x)

private def filled (m : List Fm) (t : Form Fm) : Fm :=
  t.subst (fun x _ => prune m x)

private theorem preserve (cover : CoversMarks (depth b z) p m)
    (t : Form Fm) (h : fill t ∈ p) (ht : height t ≤ 8) (ha : Ax ι b Empty (filled m t)) :
    Ax ι b Empty (prune m (fill t)) := by
  have he : prune m (fill t) = filled m t :=
    cover.pattern t _ (root 0 h) (by unfold depth; omega)
  rwa [he]

private def inductionPattern (B : Fm) : Form Fm :=
  imp (conj (all 0 (imp (.atom (.zero 0)) (v B)))
    (all 1 (imp (all 0 (imp (Form.eq 0 1) (v B)))
      (all 0 (imp (.atom (.succ 1 0)) (v B))))))
    (all 0 (v B))

variable (cover : CoversMarks (depth b z) p m)
    (pres : ∀ A, ι A = true → ι (prune m A) = true)
include cover pres

theorem CoversMarks.ax (h : a ∈ p) (ha : Ax ι b Empty a) :
    Ax ι b Empty (prune m a) := by
  let f := prune m
  cases ha with
  | k A B =>
    exact preserve cover (imp (v A) (imp (v B) (v A))) h
      (by simp only [height,v]; decide) (.k (f A) (f B))
  | s A B C =>
    exact preserve cover (imp (imp (v A) (imp (v B) (v C)))
      (imp (imp (v A) (v B)) (imp (v A) (v C)))) h
      (by simp only [height,v]; decide) (.s (f A) (f B) (f C))
  | cl A B =>
    exact preserve cover (imp (imp (neg (v A)) (neg (v B))) (imp (v B) (v A))) h
      (by simp only [height,v]; decide) (.cl (f A) (f B))
  | iL A B =>
    exact preserve cover (imp (iff (v A) (v B)) (imp (v A) (v B))) h
      (by simp only [height,v]; decide) (.iL (f A) (f B))
  | iR A B =>
    exact preserve cover (imp (iff (v A) (v B)) (imp (v B) (v A))) h
      (by simp only [height,v]; decide) (.iR (f A) (f B))
  | iI A B =>
    exact preserve cover (imp (imp (v A) (v B))
      (imp (imp (v B) (v A)) (iff (v A) (v B)))) h
      (by simp only [height,v]; decide) (.iI (f A) (f B))
  | dist x A B =>
    exact preserve cover (imp (all x (imp (v A) (v B)))
      (imp (all x (v A)) (all x (v B)))) h
      (by simp only [height,v]; decide) (.dist x (f A) (f B))
  | t x A =>
    exact preserve cover (imp (all x (v A)) (v A)) h
      (by simp only [height,v]; decide) (.t x (f A))
  | four x A =>
    exact preserve cover (imp (all x (v A)) (all x (all x (v A)))) h
      (by simp only [height,v]; decide) (.four x (f A))
  | comm x y A =>
    exact preserve cover (imp (all x (all y (v A))) (all y (all x (v A)))) h
      (by simp only [height,v]; decide) (.comm x y (f A))
  | five x A =>
    exact preserve cover (imp (neg (all x (v A))) (all x (neg (all x (v A))))) h
      (by simp only [height,v]; decide) (.five x (f A))
  | eqRefl x =>
    exact preserve cover (Form.eq x x) h (by simp only [height,Form.eq]; decide) (.eqRefl x)
  | eqSymm x y =>
    exact preserve cover (imp (Form.eq x y) (Form.eq y x)) h
      (by simp only [height,Form.eq]; decide) (.eqSymm x y)
  | eqTrans x y w =>
    exact preserve cover (imp (Form.eq x y) (imp (Form.eq y w) (Form.eq x w))) h
      (by simp only [height,Form.eq]; decide) (.eqTrans x y w)
  | den x y hxy =>
    exact preserve cover (ex x (Form.eq x y)) h
      (by simp only [height,Form.eq,ex]; decide) (.den x y hxy)
  | ax12 x y A =>
    exact preserve cover (imp (Form.eq x y)
      (imp (all y (v A)) (all x (imp (Form.eq x y) (v A))))) h
      (by simp only [height,Form.eq,v]; decide) (.ax12 x y (f A))
  | congr c x y =>
    exact preserve cover (imp (Form.eq x y) (imp (atom (c.fill x)) (atom (c.fill y)))) h
      (by simp only [height,Form.eq]; decide) (.congr c x y)
  | holeCong i => cases i
  | atomVac a x hx =>
    exact preserve cover (imp (atom a) (all x (atom a))) h
      (by simp only [height]; decide) (.atomVac a x hx)
  | holeVac i => cases i
  | bd x y A hxy =>
    exact preserve cover (iff (Form.bd x y (v A)) (all x (imp (atom (.le x y)) (v A)))) h
      (by simp only [height,v]; decide) (.bd x y (f A) hxy)
  | basic A hA =>
    have hh := base_height hA
    rw [embed_empty] at h ⊢
    rw [cover.fixed h (by unfold depth; omega)]
    simpa using (Ax.basic (admitInd := ι) (P := Empty) A hA)
  | ind A hb hw hf =>
    rw [embed_empty] at h ⊢
    have hbd : ι (f A) = true := pres A hb
    have hfr : 1 ∉ (f A).vars := prune_absent _ (by decide) hf
    have ia : Ax ι b Empty (f A).inductionAx := by
      simpa using (Ax.ind (admitInd := ι) (P := Empty) (b := b) (f A) hbd (prune_wf _ hw) hfr)
    exact preserve cover (inductionPattern A) h
      (by simp only [height,inductionPattern,conj,Form.eq,v]; decide) ia

theorem CoversMarks.step (incl : ∀ x ∈ r, x ∈ p) (ha : a ∈ p)
    (step : Step (H ι b Empty) r a) :
    Step (H ι b Empty) (r.map (prune m)) (prune m a) := by
  cases step with
  | ax h => exact .ax (cover.ax pres ha h)
  | @mp A _ hA hab =>
    have h : imp A a ∈ r := hab
    have h' := List.mem_map_of_mem (f := prune m) h
    have hm : imp A a ∈ m := cover _ (root _ (incl _ h))
    rw [prune,if_pos hm] at h'
    exact .mp (a := prune m A) (List.mem_map_of_mem hA) h'
  | @gen A x hA =>
    have hm : all x A ∈ m := cover _ (root _ ha)
    change Step _ _ (prune _ (all x A))
    rw [prune,if_pos hm]
    exact .gen x (List.mem_map_of_mem hA)

/-- A single marking list for the entire proof. Later marks can thus affect
the pruned version of an earlier line, yet never spoil its justification. -/
theorem CoversMarks.derivation (incl : ∀ x ∈ r, x ∈ p)
    (hd : Derivation (H ι b Empty) [] r) :
    Derivation (H ι b Empty) [] (r.map (prune m)) := by
  induction hd with
  | nil => exact .nil
  | @snoc r a _ step ih =>
    have subset : ∀ x ∈ r, x ∈ p := fun x h => incl x (List.mem_append_left _ h)
    rw [List.map_append,List.map_singleton]
    apply (ih subset).snoc
    rw [List.nil_append] at step ⊢
    exact cover.step pres subset (incl _ (by simp)) step

omit cover pres

variable (hι : Preserved ι)
include hι

theorem prune_ax (z : Fm) (h : a ∈ p) (ha : Ax ι b Empty a) :
    Ax ι b Empty (prune (marks (depth b z) p) a) :=
  CoversMarks.ax (z := z) (fun _ => id) (hι _) h ha

theorem prune_checkAx (z : Fm) (h : a ∈ p) (ha : checkAx ι b a = true) :
    checkAx ι b (prune (marks (depth b z) p) a) = true :=
  checkAx_complete (prune_ax hι z h (checkAx_sound ha))

theorem prune_step (z : Fm) (incl : ∀ x ∈ r, x ∈ p) (ha : a ∈ p)
    (step : Step (H ι b Empty) r a) :
    Step (H ι b Empty) (r.map (prune (marks (depth b z) p))) (prune (marks (depth b z) p) a) :=
  CoversMarks.step (z := z) (fun _ => id) (hι _) incl ha step

theorem prune_derivation (z : Fm) (incl : ∀ x ∈ r, x ∈ p)
    (hd : Derivation (H ι b Empty) [] r) :
    Derivation (H ι b Empty) [] (r.map (prune (marks (depth b z) p))) :=
  CoversMarks.derivation (z := z) (fun _ => id) (hι _) incl hd

theorem prune_proof (h : checkProof ι b p a = true) :
    checkProof ι b (simplified b a p) a = true := by
  obtain ⟨r,rfl,hd⟩ := checkProof_iff.mp h
  refine checkProof_iff.mpr ⟨r.map (prune (marks (depth b a) (r ++ [a]))),?_,prune_derivation hι a (fun _ => id) hd⟩
  rw [simplified,List.map_append,List.map_singleton,prune_final]

theorem prune_codes (h : checkProof ι b p a = true) :
    checkCode ι b (proofCode (simplified b a p)) (code a) = true ∧
      proofCode (simplified b a p) < (proofCode p + 2) ^ 3 ∧
      proofCode (retained (depth b a) p) < (proofCode p + 2) ^ (depth b a + 3) := by
  have hp : 0 < cost weight p := by
    obtain ⟨r,rfl,_⟩ := checkProof_iff.mp h
    rw [cost_append,cost_single,weight]
    omega
  rw [checkCode_encode]
  exact ⟨prune_proof hι h,Bound.proofCode_affine (n := 0) (c := 2) hp (simplified_cost b a p),
    Bound.proofCode_affine (n := 0) (c := depth b a + 2) hp (budget _ _)⟩


omit hι

/-- The same standard exponent works for every positive or zero graph rank. -/
theorem prune_rank_codes (h : checkProof (test i) b p a = true) :
    checkCode (test i) b (proofCode (simplified b a p)) (code a) = true ∧
      proofCode (simplified b a p) < (proofCode p + 2) ^ 3 ∧
      proofCode (retained (depth b a) p) < (proofCode p + 2) ^ (depth b a + 3) :=
  prune_codes (test_preserved i) h

/-- A result directly on ordinary numerical codes with no assumption that
    the input sequence has already been decoded. -/
theorem prune_from_code {q : Nat} (h : checkCode (test i) b q (code a) = true) :
    ∃ r : List Fm, q = proofCode r ∧
    checkCode (test i) b (proofCode (simplified b a r)) (code a) = true ∧
    proofCode (simplified b a r) < (q + 2)^3 ∧
    proofCode (retained (depth b a) r) < (q + 2)^(depth b a + 3) := by
  obtain ⟨p,rfl,d⟩ := check_code_iff.mp (checkCode_iff.mp h)
  exact ⟨p ++ [a],rfl,prune_rank_codes (checkProof_iff.mpr ⟨p,rfl,d⟩)⟩

end SIT.FragCalc.Pruning
