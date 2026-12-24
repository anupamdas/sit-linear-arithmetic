import SIT.Template
import SIT.Linear
import SIT.Bound

/-!
# From a finite collection of schematic proofs to an external replay bound

The local arithmetic proofs are a separate obligation. An entry has a
fixed proof schema, some premises such as name certificates, and a conclusion.
Coverage requires literal matching after substitution. The cost of the fixed
proof is derived here, independently of how many times it is used.
-/
namespace SIT.Patterns
open Form Replay Linear
variable {b : List Fm} {A B : Fm} {m n : Nat}

abbrev Seg (b : List Fm) := Block (H b Empty) weight

theorem join (h : Seg b [] (imp A B) m) (ha : Seg b [] A n) :
    Seg b [] B (m + n + weight B) := by
  obtain ⟨p,hp,up⟩ := h
  obtain ⟨q,hq,uq⟩ := ha
  refine ⟨_, (hp.append_independent hq).snoc (.mp (a := A) (by simp) (by simp [H])), ?_⟩
  rw [cost_append, cost_single, cost_append]
  omega

theorem discharge (h : Seg b [] (imp A B) m) :
    Seg b [A] B (m + weight B) := by
  obtain ⟨p,hp,up⟩ := h
  refine ⟨_, (hp.weaken (Δ := [A]) (by simp)).snoc
    (.mp (a := A) (by simp) (by simp [H])), ?_⟩
  rw [cost_append, cost_single]
  omega

def chain {P : Type} (premises : List (Form P)) (goal : Form P) :=
  premises.foldr imp goal

theorem peel (ps : List Fm) (h : Seg b [] (chain ps A) m)
    (facts : ∀ a ∈ ps, Seg b [] a n) :
    Seg b [] A (m + ps.length * (n + weight (chain ps A))) := by
  induction ps generalizing m with
  | nil => simpa [chain] using h
  | cons a ps ih =>
    have hp := facts a (by simp)
    have hj := join (A := a) (B := chain ps A) h hp
    have hr := ih hj (fun z hz => facts _ (.tail a hz))
    apply hr.mono
    have hw : weight (chain ps A) ≤ weight (chain (a :: ps) A) := by
      simp only [chain, List.foldr_cons, weight, len]
      omega
    have hk := Nat.mul_le_mul_left ps.length (Nat.add_le_add_left hw n)
    rw [List.length_cons, Nat.succ_mul]
    omega

structure Entry (b : List Fm) where
  premises : List (Form Nat)
  goal : Form Nat
  proof : Uniform b (chain premises goal)

/-- An ordinary fixed template proof supplies an entry for every sufficiently
    large prefix. No cost hypothesis on that proof is required. -/
theorem compile (ps : List (Form Nat)) (a : Form Nat)
    (h : Provable b (chain ps a)) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
    ∃ e : Entry b, e.premises = ps.map (subst (pass W v)) ∧ e.goal = a.subst (pass W v) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨(p ++ [chain ps a]).flatMap Form.vars, fun W hw => ?_⟩
  have cov : ∀ z ∈ p ++ [chain ps a], Covers W v z := by
    intro z hz x hx
    by_cases he : x = v
    · exact .inl he
    · exact .inr (hw x (List.mem_flatMap.mpr ⟨z, hz, hx⟩) he)
  have hu := translate_lines hp cov (chain ps a) (by simp)
  have he : (chain ps a).subst (pass W v) =
      chain (ps.map (subst (pass W v))) (a.subst (pass W v)) := by
    clear hu cov hp hw
    induction ps <;> simp_all [chain, subst]
  rw [he] at hu
  exact ⟨⟨_,_,hu⟩,rfl,rfl⟩

def Fits (e : Entry b) (n : Nat) (a : Fm) : Prop :=
  ∃ f : Nat → Fm, (∀ i, (f i).len ≤ n) ∧ inst f e.goal = a ∧
    ∀ z ∈ e.premises, Seg b [] (inst f z) n

theorem Entry.bound (e : Entry b) :
    ∃ k, ∀ n a, Fits e n a → Seg b [] a (k * (n+1)) := by
  obtain ⟨k,hk⟩ := e.proof.linear
  let r := chain e.premises e.goal
  refine ⟨k + e.premises.length * (r.len + 2), ?_⟩
  rintro n _ ⟨f,hf,rfl,hp⟩
  have h := hk n f hf
  have he : inst f r = chain (e.premises.map (inst f)) (inst f e.goal) := by
    unfold r
    generalize e.premises = ps
    induction ps <;> simp_all [chain, inst, subst]
  change Seg b [] (inst f r) _ at h
  rw [he] at h
  apply (peel (e.premises.map (inst f)) h (n := n) ?_).mono
  · rw [List.length_map, ← he, Nat.add_mul, Nat.mul_assoc]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    have hl := inst_len r f hf
    rw [Nat.add_mul, weight]
    omega
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact hp y hy

def Covered (es : List (Entry b)) (n : Nat) (a : Fm) := ∃ e ∈ es, Fits e n a

theorem finite_bound (es : List (Entry b)) :
    ∃ k, ∀ n a, Covered es n a → Seg b [] a (k * (n+1)) := by
  induction es with
  | nil => exact ⟨0, by simp [Covered]⟩
  | cons e es ih =>
    obtain ⟨k,hk⟩ := e.bound
    obtain ⟨l,hl⟩ := ih
    refine ⟨k+l, ?_⟩
    rintro n a ⟨z,hz,hf⟩
    rw [Nat.add_mul]
    rcases List.mem_cons.mp hz with rfl | h
    · exact (hk n a hf).mono (Nat.le_add_right _ _)
    · exact (hl n a ⟨z,h,hf⟩).mono (Nat.le_add_left _ _)

/-- The finite coverage conditions are the obligations on a particular
    template library. They allow supplementary proofs of name facts. -/
structure Cover (b : List Fm) (L : Fm → Fm) where
  entries : List (Entry b)
  D : Nat
  ax : ∀ a, Ax b Empty a → Covered entries (D * weight a) (L a)
  gen : ∀ x a, Covered entries (D * weight (all x a)) (imp (L a) (L (all x a)))
  attach : ∀ a c, Covered entries (D * weight (imp a c))
    (imp (L (imp a c)) (imp (L a) (L c)))

theorem Cover.blocks {L : Fm → Fm} (s : Cover b L) {R : Nat}
    (hl : ∀ a, weight (L a) ≤ R * weight a) :
    ∃ K, Local (H b Empty) (H b Empty) weight weight L K := by
  obtain ⟨k,hk⟩ := finite_bound s.entries
  let C := k * (s.D + 1)
  have core : ∀ a z : Fm, Covered s.entries (s.D * weight a) z →
      Seg b [] z (C * weight a) := by
    intro a z hz
    apply (hk _ _ hz).mono
    unfold C
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    apply Nat.mul_le_mul_left
    unfold weight
    omega
  refine ⟨C + R, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a
    rw [Nat.add_mul]
    exact Nat.le_trans (hl a) (Nat.le_add_left _ _)
  · intro a ha
    rw [Nat.add_mul]
    exact (core a _ (s.ax a ha)).mono (Nat.le_add_right _ _)
  · intro x a
    rw [Nat.add_mul]
    exact (discharge (core _ _ (s.gen x a))).mono (Nat.add_le_add_left (hl (all x a)) _)
  · intro a c
    have h : weight (imp (L a) (L c)) ≤ R * weight (imp a c) := by
      have ha := hl a
      have hc := hl c
      have he : weight (imp a c) = weight a + weight c := by simp [weight,len]; omega
      rw [he, Nat.mul_add]
      simp only [weight,len] at *
      omega
    rw [Nat.add_mul]
    exact (discharge (core _ _ (s.attach a c))).mono (Nat.add_le_add_left h _)

/-- End-to-end external cost bound. The tail is an ordinary fixed proof
    of the evaluation implication. No global proof transformer is assumed. -/
theorem external (s : Library) (out : Form Bool) (once : Single out)
    (cover : Cover b (s.scheme.line out))
    (tail : Provable b (imp (s.scheme.line out A) B)) :
    ∃ d : Nat, ∀ p, Bound.Check b p (Words.code A) →
      ∃ q ≤ (p + 2)^d, Bound.Check b q (Words.code B) := by
  obtain ⟨_,hl⟩ := cover.blocks (s.line_bound out once)
  obtain ⟨p,hp⟩ := tail
  exact Bound.polynomial_replay hl
    (discharge (hp.block weight (by simp : imp (s.scheme.line out A) B ∈ _)))

end SIT.Patterns
