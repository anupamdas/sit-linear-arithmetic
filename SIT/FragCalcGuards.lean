import SIT.FragCalcPruning
import SIT.FragAdmission

/-!
# Guard-aware pruning for functional induction

A kept guarded quantifier needs the immediately following implication
and the entire literal guard. Enlarge the original marking once. Every
new mark is either an implication or lies inside a fully marked guard,
so the enlargement itself cannot give rise to new obligations. This
also handles the case when equality with another occurrence propagated
a mark from an unrelated line. The number of extra layers depends only
on the single fixed length graph.
-/
namespace SIT.FragPresentation.Guards
open Marking Form FragCalc.Pruning FragRank

variable {L a b c g : Fm} {m p : List Fm} {x d k : Nat}

theorem guard_height (L : Fm) (x : Nat) (o : Instr) :
    height (o.guard L x) ≤ guardHeight L + 6 := by
  have h := MSP.height L
  cases o <;> simp only [Instr.guard, Instr.sizeGraph, MSP.graph, Form.eq, height, guardHeight,
    Nat.zero_max,Nat.add_assoc,Nat.reduceAdd,← Nat.add_max_add_right,Nat.max_le] <;> omega

def extra (L : Fm) : Fm → List Fm
  | .all x (.imp g b) =>
    if (Instr.read L x g).isSome then .imp g b :: marks (height g) [g] else []
  | _ => []

def guarded (L : Fm) (m : List Fm) := m ++ m.flatMap (extra L)

theorem old (L : Fm) (h : a ∈ m) : a ∈ guarded L m := List.mem_append_left _ h

theorem chosen (h : a ∈ m) (ha : c ∈ extra L a) : c ∈ guarded L m :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,h,ha⟩)

theorem add_marks (ha : a ∈ marks d p) (hc : c ∈ marks k [a]) : c ∈ marks (d+k) p := by
  induction k generalizing c with
  | zero =>
    rw [marks,List.mem_singleton] at hc
    exact hc.symm ▸ ha
  | succ k ih =>
    rcases List.mem_append.mp hc with h|h
    · obtain rfl := List.mem_singleton.mp h
      exact marks_mono ha (by omega)
    obtain ⟨u,hu,he⟩ := List.mem_flatMap.mp h
    exact next (ih hu) he

theorem child_height (h : c ∈ children a) : height c < height a := by
  cases a with
  | hole i => cases i
  | atom => simp [children] at h
  | imp | iff =>
    simp [children] at h
    rcases h with rfl|rfl <;> simp only [height] <;> omega
  | neg | all | bd =>
    simp only [children,List.mem_singleton] at h
    subst c
    simp [height]

theorem below (h : c ∈ marks d [g]) :
    ∃ k, c ∈ marks k [g] ∧ k + height c ≤ height g := by
  induction d generalizing c with
  | zero =>
    rw [marks,List.mem_singleton] at h
    subst c
    exact ⟨0,by simp [marks],by omega⟩
  | succ d ih =>
    rcases List.mem_append.mp h with h|h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨0,by simp [marks],by omega⟩
    obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp h
    obtain ⟨k,hk,le⟩ := ih ha
    exact ⟨k+1,next hk hc,by have := child_height hc;omega⟩

theorem full_guard (h : CoversMarks (height g) [g] m) (hc : c ∈ marks (height g) [g]) :
    prune m c = c := by
  obtain ⟨k,hk,le⟩ := below hc
  have cov : CoversMarks (height c) [c] m :=
    fun _ ha => h _ (marks_mono (add_marks hk ha) le)
  exact cov.fixed (List.mem_singleton.mpr rfl) (Nat.le_refl _)

theorem extra_iff :
    c ∈ extra L a ↔ ∃ x g b, a = all x (imp g b) ∧ (Instr.read L x g).isSome = true ∧
      (c = imp g b ∨ c ∈ marks (height g) [g]) := by
  cases a with
  | all x t =>
    cases t with
    | imp g b =>
      by_cases e : (Instr.read L x g).isSome = true <;> simp [extra,e,and_assoc]
    | _ => simp [extra]
  | _ => simp [extra]

theorem guarded_depth (h : c ∈ guarded L (marks d p)) :
    c ∈ marks (d + (guardHeight L + 8)) p := by
  rcases List.mem_append.mp h with h|h
  · exact marks_mono h (by omega)
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp h
  obtain ⟨x,g,b,rfl,e,he⟩ := extra_iff.mp hc
  have h₁ := next ha (c := imp g b) (by simp [children])
  rcases he with rfl|he
  · exact marks_mono h₁ (by omega)
  have h₂ := next h₁ (c := g) (by simp [children])
  obtain ⟨o,ho⟩ := Option.isSome_iff_exists.mp e
  have hg : height g ≤ guardHeight L + 6 := (Instr.read_iff.mp ho).2.symm ▸ guard_height L x o
  exact marks_mono (add_marks h₂ he) (by omega)

/-- Every marked word, and each immediate child, is charged at the
    original printed occurrence plus a fixed number of layers. -/
theorem guarded_retained (h : a ∈ guarded L (marks d p))
    (hc : c = a ∨ c ∈ children a) : c ∈ retained (d + (guardHeight L + 8)) p :=
  hc.elim (fun eq => eq.symm ▸ keep (guarded_depth h)) (child (guarded_depth h))

theorem guard_preserved (h : all x (imp g b) ∈ guarded L m)
    (e : (Instr.read L x g).isSome = true) :
    imp g b ∈ guarded L m ∧ prune (guarded L m) g = g := by
  rcases List.mem_append.mp h with h|h
  · have e' : ∀ z, z = imp g b ∨ z ∈ marks (height g) [g] → z ∈ guarded L m :=
      fun _ hz => chosen h (extra_iff.mpr ⟨x,g,b,rfl,e,hz⟩)
    have cov : CoversMarks (height g) [g] (guarded L m) := fun z hz => e' z (Or.inr hz)
    exact ⟨e' _ (Or.inl rfl), cov.fixed (List.mem_singleton.mpr rfl) (Nat.le_refl _)⟩
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp h
  obtain ⟨y,t,u,eq,et,he⟩ := extra_iff.mp hc
  have cov : CoversMarks (height t) [t] (guarded L m) :=
    fun z hz => chosen ha (extra_iff.mpr ⟨y,t,u,eq,et,Or.inr hz⟩)
  rcases he with he|he
  · contradiction
  obtain ⟨k,hk,le⟩ := below he
  have h₁ := next hk (c := imp g b) (by simp [children])
  have h₂ := next h₁ (c := g) (by simp [children])
  simp only [height] at le
  exact ⟨cov _ (marks_mono h₁ (by omega)), full_guard cov (marks_mono h₂ (by omega))⟩

def Lowers (u v : Option Ranks) :=
  ∀ r, v = some r → ∃ s, u = some s ∧ s.pos ≤ r.pos ∧ s.neg ≤ r.neg

private theorem trivial_rank (L : Fm) (v : Option Ranks) : Lowers (rank L fallback) v :=
  fun _ _ => ⟨.atom,rfl,Nat.zero_le _,Nat.zero_le _⟩

private theorem unary {u v : Option Ranks} (h : Lowers u v) (f : Ranks → Ranks)
    (mono : ∀ a b : Ranks, a.pos ≤ b.pos → a.neg ≤ b.neg →
      (f a).pos ≤ (f b).pos ∧ (f a).neg ≤ (f b).neg) :
    Lowers (u.map f) (v.map f) := by
  intro r e
  cases v with
  | none => contradiction
  | some a =>
    cases e
    obtain ⟨s,rfl,hp,hn⟩ := h _ rfl
    exact ⟨_,rfl,mono _ _ hp hn⟩

private theorem binary {u v w z : Option Ranks} (h : Lowers u v) (k : Lowers w z)
    (f : Ranks → Ranks → Ranks)
    (mono : ∀ a b c d : Ranks, a.pos ≤ b.pos → a.neg ≤ b.neg →
      c.pos ≤ d.pos → c.neg ≤ d.neg →
      (f a c).pos ≤ (f b d).pos ∧ (f a c).neg ≤ (f b d).neg) :
    Lowers (do return f (← u) (← w)) (do return f (← v) (← z)) := by
  intro r e
  cases v with
  | none => contradiction
  | some a =>
    cases z with
    | none => contradiction
    | some b =>
      cases e
      obtain ⟨s,rfl,hp,hn⟩ := h _ rfl
      obtain ⟨t,rfl,kp,kn⟩ := k _ rfl
      exact ⟨_,rfl,mono _ _ _ _ hp hn kp kn⟩

/-- Both polarities survive pruning. A recognized guard does not
    contribute to either polarity, because the same literal instruction
    is still recognized after pruning. -/
theorem prune_rank (L : Fm) (m : List Fm) (a : Fm) :
    Lowers (rank L (prune (guarded L m) a)) (rank L a) := by
  induction a using rank.induct L with
  | case1 a =>
    rw [prune];split
    · exact fun r e => ⟨r,e,Nat.le_refl _,Nat.le_refl _⟩
    · exact trivial_rank _ _
  | case2 a ih =>
    rw [prune];split
    · exact unary ih Ranks.flip fun _ _ x y => ⟨y,x⟩
    · exact trivial_rank _ _
  | case3 a b ih jh =>
    rw [prune];split
    · exact binary ih jh Ranks.arrow fun _ _ _ _ _ _ _ _ => by
        simp only [Ranks.arrow,Ranks.flip,Ranks.join];omega
    · exact trivial_rank _ _
  | case4 a b ih jh =>
    rw [prune];split
    · exact binary ih jh Ranks.equiv fun _ _ _ _ _ _ _ _ => by
        simp only [Ranks.equiv,Ranks.arrow,Ranks.flip,Ranks.join];omega
    · exact trivial_rank _ _
  | case5 y a => simp [Lowers,rank]
  | case6 x y a ne ih =>
    rw [prune];split
    · simp only [rank,if_neg ne]
      exact unary ih Ranks.univ fun _ _ _ _ => by simp only [Ranks.univ];omega
    · exact trivial_rank _ _
  | case7 x g a he ih =>
    rw [prune];split
    · next hx =>
      obtain ⟨h₁,h₂⟩ := guard_preserved hx he
      rw [prune,if_pos h₁,h₂,rank,if_pos he,rank,if_pos he]
      exact ih
    · exact trivial_rank _ _
  | case8 x g a he => simp [Lowers,rank,he]
  | case9 x a no =>
    cases a with
    | imp => exact (no _ _ rfl).elim
    | _ => simp [Lowers,rank]

theorem prune_admits (L : Fm) (m : List Fm) (i : Nat) (a : Fm)
    (h : admits L i a = true) : admits L i (prune (guarded L m) a) = true := by
  obtain ⟨r,e,le⟩ := admits_iff.mp h
  obtain ⟨s,es,lt,_⟩ := prune_rank L m a r e
  exact admits_iff.mpr ⟨s,es,Nat.le_trans lt le⟩

/-- The missing implication really can destroy admission at rank zero. -/
theorem arbitrary_pruning_fails (L : Fm) :
    ∃ m : List Fm, ∃ a : Fm, admits L 0 a = true ∧ admits L 0 (prune m a) = false := by
  let a := bind L 0 .zero fallback
  refine ⟨[a],a,?_,?_⟩
  · rw [admits,rank_bind (by decide : Instr.Valid 0 .zero)]
    rfl
  · simp [a,bind,Instr.guard,prune,admits,rank,fallback,Form.eq]

end SIT.FragPresentation.Guards

namespace SIT.FragPresentation.Guards
open FragCalc FragCalc.Pruning Marking FragCheck Replay Words
variable {L a : Fm} {p b : List Fm} {i : Nat}

def simplify (L : Fm) (b : List Fm) (a : Fm) (p : List Fm) :=
  p.map (prune (guarded L (marks (depth b a) p)))

def slots (L : Fm) (b : List Fm) (a : Fm) (p : List Fm) :=
  retained (depth b a + (guardHeight L + 8)) p

theorem slots_cover {x y : Fm} (h : x ∈ guarded L (marks (depth b a) p))
    (hy : y = x ∨ y ∈ children x) : y ∈ slots L b a p :=
  guarded_retained h hy

theorem slots_cost (L : Fm) (b : List Fm) (a : Fm) (p : List Fm) :
    cost weight (slots L b a p) ≤ (depth b a + (guardHeight L + 8) + 2) * cost weight p :=
  budget _ _

theorem simplified_cost (L : Fm) (b : List Fm) (a : Fm) (p : List Fm) :
    cost weight (simplify L b a p) ≤ 2 * cost weight p := by
  unfold simplify
  generalize guarded L _ = m
  induction p with
  | nil => exact Nat.le_refl _
  | cons x p ih =>
    simp only [List.map_cons,cost,weight]
    rw [Nat.mul_add]
    exact Nat.add_le_add (by have := prune_len m x;omega) ih

theorem prune_proof (h : checkProof (admits L i) b p a = true) :
    checkProof (admits L i) b (simplify L b a p) a = true := by
  obtain ⟨r,rfl,hd⟩ := checkProof_iff.mp h
  let m := guarded L (marks (depth b a) (r ++ [a]))
  have cover : CoversMarks (depth b a) (r ++ [a]) m := fun _ => old L
  have sem := cover.derivation (prune_admits L _ i) (fun _ => id) hd
  have eq : prune m a = a := cover.fixed (by simp) (by unfold depth;omega)
  refine checkProof_iff.mpr ⟨r.map (prune m),?_,sem⟩
  change (r ++ [a]).map (prune m) = _
  rw [List.map_append,List.map_singleton,eq]

/-- Numerical proof and retained-word bounds for the guarded calculus.
    The exponent is independent of the input and of the rank. -/
theorem prune_codes (h : checkProof (admits L i) b p a = true) :
    checkCode (admits L i) b (proofCode (simplify L b a p)) (code a) = true ∧
      proofCode (simplify L b a p) < (proofCode p + 2)^3 ∧
      proofCode (slots L b a p) <
        (proofCode p + 2)^(depth b a + (guardHeight L + 8) + 3) := by
  have hp : 0 < cost weight p := by
    obtain ⟨r,rfl,_⟩ := checkProof_iff.mp h
    rw [cost_append,cost_single,weight]
    omega
  rw [checkCode_encode]
  exact ⟨prune_proof h,Bound.proofCode_affine (n := 0) (c := 2) hp (simplified_cost L b a p),
    Bound.proofCode_affine (n := 0) (c := depth b a + (guardHeight L + 8) + 2) hp (slots_cost L b a p)⟩

theorem prune_from_code {q : Nat} (h : checkCode (admits L i) b q (code a) = true) :
    ∃ p : List Fm, q = proofCode p ∧
      checkCode (admits L i) b (proofCode (simplify L b a p)) (code a) = true ∧
      proofCode (simplify L b a p) < (q + 2)^3 ∧
      proofCode (slots L b a p) < (q + 2)^(depth b a + (guardHeight L + 8) + 3) := by
  obtain ⟨p,rfl,d⟩ := check_code_iff.mp (checkCode_iff.mp h)
  exact ⟨p ++ [a],rfl,prune_codes (checkProof_iff.mpr ⟨p,rfl,d⟩)⟩

end SIT.FragPresentation.Guards
