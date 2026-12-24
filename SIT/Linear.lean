import SIT.Hilbert

/-!
# Linear size of the recursively constructed graph formulas

The two Boolean predicate letters refer to the immediate child formulas,
in order. A node may choose its template according to the source syntax.
Its local size charge includes the descriptions of the individual variables
written at this node. No child formula is included in the local charge.
-/

namespace SIT.Linear

open Form

/-- Count occurrences of one designated unary predicate in the actual syntax. -/
def uses (i : Bool) : Form Bool → Nat
  | .atom _ => 0
  | .hole j _ => if i = j then 1 else 0
  | .imp a b | .iff a b => uses i a + uses i b
  | .neg a | .all _ a | .bd _ _ a => uses i a

/-- A context is allowed to omit either child. -/
def Single (c : Form Bool) : Prop := ∀ i, uses i c ≤ 1

/-- Substitution of larger formulas pays a separate cost for each occurrence.
    The bound includes both the guard and the prefix when those are present. -/
theorem subst_bound (c : Form Bool) (f g : Bool → Nat → Fm) (p q : Nat)
    (h₀ : ∀ t, (f false t).len ≤ (g false t).len + p)
    (h₁ : ∀ t, (f true t).len ≤ (g true t).len + q) :
    (c.subst f).len ≤ (c.subst g).len + uses false c * p + uses true c * q := by
  induction c with
  | atom a => simp [subst, uses]
  | hole i t =>
    cases i
    · simpa [subst, uses] using h₀ t
    · simpa [subst, uses] using h₁ t
  | imp _ _ ih ig | iff _ _ ih ig =>
    simp only [subst, len, uses, Nat.add_mul]
    omega
  | neg _ ih | all _ _ ih | bd _ _ _ ih =>
    simp only [subst, len, uses]
    omega

theorem prefix_bound (W : List Nat) {a b : Fm} {d : Nat} (h : a.len ≤ b.len + d) :
    ((fol Empty).prefix W a).len ≤ ((fol Empty).prefix W b).len + d := by
  induction W with
  | nil => exact h
  | cons x W ih =>
    simp only [Logic.prefix, List.foldr_cons, fol, Form.len] at ih ⊢
    omega

theorem slot_bound (W : List Nat) (v t : Nat) {a b : Fm} {d : Nat}
    (h : a.len ≤ b.len + d) :
    ((fol Empty).slot W v a t).len ≤ ((fol Empty).slot W v b t).len + d := by
  have hp := prefix_bound W h
  unfold Logic.slot Logic.atVar
  split
  · exact hp
  · simp only [fol, Form.len] at hp ⊢
    omega

/-- Replace the two predicate letters by the two children, using the same
    equality guard and universal prefix as in the Hilbert proof translation. -/
def fill (W : List Nat) (v : Nat) (c : Form Bool) (a b : Fm) : Fm :=
  c.subst fun i => (fol Empty).slot W v (if i then b else a)

/-- Local size, measured with fixed dummy formulas in the slots. -/
def skeleton (W : List Nat) (v : Nat) (c : Form Bool) : Nat :=
  (fill W v c bot bot).len

theorem fill_bound (W : List Nat) (v : Nat) (c : Form Bool) (a b : Fm)
    (p q : Nat) (hc : Single c) (ha : a.len ≤ (bot : Fm).len + p)
    (hb : b.len ≤ (bot : Fm).len + q) :
    (fill W v c a b).len ≤ skeleton W v c + p + q := by
  unfold skeleton fill
  refine Nat.le_trans (subst_bound c _ (fun i => (fol Empty).slot W v (if i then bot else bot)) p q
    (fun t => slot_bound W v t ha) (fun t => slot_bound W v t hb)) ?_
  have h₀ := Nat.mul_le_mul_right p (hc false)
  have h₁ := Nat.mul_le_mul_right q (hc true)
  rw [Nat.one_mul] at h₀ h₁
  omega

/-- Cost of the root constructor in the unshared source syntax. -/
def head : Fm → Nat
  | .atom a => a.len
  | .hole i _ => nomatch i
  | .neg _ | .imp .. | .iff .. => 1
  | .all x _ => 1 + varLen x
  | .bd x y _ => 1 + varLen x + varLen y

theorem head_pos (a : Fm) : 1 ≤ head a := by
  cases a with
  | hole i => cases i
  | _ => simp only [head, Atom.len] <;> omega

/-- The only size hypothesis is about each unexpanded node template. -/
structure Scheme (K : Nat) where
  W : List Nat
  v : Nat
  node : Fm → Form Bool
  single : ∀ a, Single (node a)
  localBound : ∀ a, skeleton W v (node a) ≤ K * head a

namespace Scheme

variable {K : Nat} (s : Scheme K)

def graph : Fm → Fm
  | .atom a => fill s.W s.v (s.node (.atom a)) bot bot
  | .hole i _ => nomatch i
  | .imp a b => fill s.W s.v (s.node (.imp a b)) (graph a) (graph b)
  | .iff a b => fill s.W s.v (s.node (.iff a b)) (graph a) (graph b)
  | .neg a => fill s.W s.v (s.node (.neg a)) (graph a) bot
  | .all x a => fill s.W s.v (s.node (.all x a)) (graph a) bot
  | .bd x y a => fill s.W s.v (s.node (.bd x y a)) (graph a) bot

private theorem combine (a b c : Fm) (p q : Nat)
    (hb : b.len ≤ (bot : Fm).len + p) (hc : c.len ≤ (bot : Fm).len + q) :
    (fill s.W s.v (s.node a) b c).len ≤ K * head a + p + q := by
  exact Nat.le_trans (fill_bound s.W s.v _ b c p q (s.single a) hb hc)
    (Nat.add_le_add_right (Nat.add_le_add_right (s.localBound a) p) q)

/-- No cost for sharing is subtracted. Each child body is counted once in
    each use of its parent, even when both children are equal. -/
theorem graph_bound (a : Fm) : (s.graph a).len ≤ K * a.len := by
  induction a with
  | atom a => exact s.localBound (.atom a)
  | hole i => cases i
  | imp a b ha hb | iff a b ha hb =>
    rw [graph, len, Nat.mul_add, Nat.mul_add]
    exact s.combine _ _ _ _ _ (by omega) (by omega)
  | neg a h | all _ a h | bd _ _ a h =>
    rw [graph, len, Nat.mul_add]
    exact s.combine _ _ _ _ 0 (by omega) (by omega)

/-- A final fixed context converts the graph into the lifted proof line. -/
def line (out : Form Bool) (a : Fm) : Fm :=
  fill s.W s.v out (s.graph a) bot

end Scheme

/-- A larger common coefficient may absorb both the wrapper and other
    local proof segments. -/
theorem Scheme.line_bound_of_le {K C : Nat} (s : Scheme K)
    (out : Form Bool) (once : Single out) (hK : K ≤ C)
    (budget : skeleton s.W s.v out + 1 ≤ C) (a : Fm) :
    weight (s.line out a) ≤ C * weight a := by
  have h := Nat.le_trans (s.graph_bound a) (Nat.mul_le_mul_right a.len hK)
  have hl := fill_bound s.W s.v out (s.graph a) bot (C * a.len) 0 once
    (by omega) (by omega)
  unfold Scheme.line weight
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- This has the conclusion used by `Replay.Local.line` with `SIT.weight`. -/
theorem Scheme.line_bound {K : Nat} (s : Scheme K) (out : Form Bool) (once : Single out)
    (budget : skeleton s.W s.v out + 1 ≤ K) (a : Fm) :
    weight (s.line out a) ≤ K * weight a :=
  s.line_bound_of_le out once (Nat.le_refl K) budget a

/-! ## Finite templates with slots for individual variables -/

/-- The only variable names charged to the root. -/
def headNames : Fm → List Nat
  | .atom a => a.vars
  | .hole i _ => nomatch i
  | .neg _ | .imp .. | .iff .. => []
  | .all x _ => [x]
  | .bd x y _ => [x,y]

theorem head_eq (a : Fm) :
    head a = 1 + ((headNames a).map varLen).sum := by
  cases a with
  | hole i => cases i
  | _ => simp [head, headNames, Atom.len, Nat.add_assoc]

private theorem member_bound {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e | hy
    · omega
    · have := ih hy
      omega

/-- If a template asks for a missing name, use the shortest name. -/
def nameAt (a : Fm) (i : Nat) : Nat := ((headNames a)[i]?).getD 0

theorem nameAt_bound (a : Fm) (i : Nat) : varLen (nameAt a i) ≤ head a := by
  unfold nameAt
  cases h : (headNames a)[i]? with
  | none => exact head_pos a
  | some x =>
    have hm := member_bound (List.mem_map_of_mem (f := varLen) (List.mem_of_getElem? h))
    rw [head_eq]
    exact Nat.le_trans hm (Nat.le_add_left _ _)

/-- A template may use either child name or any of the root variables.
    Only the two recursive child positions require a multiplicity check. -/
abbrev Template := Form (Sum Bool Nat)

def expand (W : List Nat) (v : Nat) (c : Template) (r : Nat → Fm) : Form Bool :=
  c.subst fun
    | .inl i, t => .hole i t
    | .inr j, t => ((fol Empty).slot W v (r j) t).embed

private theorem uses_embed (i : Bool) (a : Fm) :
    uses i (a.embed : Form Bool) = 0 := by
  unfold embed
  induction a with
  | hole j => cases j
  | _ => simp_all [Form.subst, uses]

theorem uses_expand (W : List Nat) (v : Nat) (i : Bool) (c : Template)
    (r s : Nat → Fm) :
    uses i (expand W v c r) = uses i (expand W v c s) := by
  induction c with
  | hole j t => cases j <;> simp [expand, Form.subst, uses_embed]
  | _ => simp_all [expand, Form.subst, uses]

/-- There is no restriction on the number of variable slots in a fixed
    template. Its own length bounds their total multiplicity. -/
theorem expand_bound (W : List Nat) (v : Nat) (c : Template)
    (r : Nat → Fm) (d : Nat) (hr : ∀ i, (r i).len ≤ d) :
    skeleton W v (expand W v c r) ≤
      skeleton W v (expand W v c (fun _ => bot)) + c.len * d := by
  induction c with
  | atom a => simp [skeleton, fill, expand, subst]
  | hole j t =>
    cases j with
    | inl i => simp [skeleton, fill, expand, subst]
    | inr j =>
      have h := slot_bound W v t (a := r j) (b := bot) (d := d)
        (Nat.le_trans (hr j) (Nat.le_add_left d _))
      simp only [skeleton, fill, expand, subst, subst_embed, embed_empty,
        len, Nat.add_mul, Nat.one_mul]
      omega
  | imp _ _ ih ig | iff _ _ ih ig =>
    simp only [skeleton, fill, expand, subst, len, Nat.add_mul, Nat.one_mul] at ih ig ⊢
    omega
  | neg _ ih | all _ _ ih | bd _ _ _ ih =>
    simp only [skeleton, fill, expand, subst, len, Nat.add_mul, Nat.one_mul] at ih ⊢
    omega

structure Library where
  W : List Nat
  v : Nat
  pool : List Template
  choose : Fm → Template
  member : ∀ a, choose a ∈ pool
  once : ∀ c ∈ pool, Single (expand W v c (fun _ => bot))
  name : Nat → Fm
  D : Nat
  nameBound : ∀ x, (name x).len ≤ D * varLen x

namespace Library
variable (s : Library)

def rate (c : Template) :=
  skeleton s.W s.v (expand s.W s.v c (fun _ => bot)) + c.len * s.D

def K := (s.pool.map s.rate).sum

def node (a : Fm) :=
  expand s.W s.v (s.choose a) (fun i => s.name (nameAt a i))

theorem node_single (a : Fm) : Single (s.node a) := by
  intro i
  unfold node
  rw [uses_expand _ _ _ _ _ (fun _ => bot)]
  exact s.once _ (s.member a) i

theorem node_bound (a : Fm) : skeleton s.W s.v (s.node a) ≤ s.K * head a := by
  have h : s.rate (s.choose a) ≤ s.K :=
    member_bound (List.mem_map_of_mem (s.member a))
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right (head a) h)
  refine Nat.le_trans (expand_bound _ _ _ _ (s.D * head a) ?_) ?_
  · intro i
    exact Nat.le_trans (s.nameBound _) (Nat.mul_le_mul_left s.D (nameAt_bound a i))
  · unfold rate
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (head_pos a)) _

/-- A finite library gives the local size estimate without assuming any
    bound on recursively transformed formulas. -/
def scheme : Scheme s.K :=
  ⟨s.W, s.v, s.node, s.node_single, s.node_bound⟩

theorem line_bound (out : Form Bool) (once : Single out) (a : Fm) :
    weight (s.scheme.line out a) ≤
      (s.K + skeleton s.W s.v out + 1) * weight a :=
  s.scheme.line_bound_of_le out once (by omega) (by
    change skeleton s.W s.v out + 1 ≤ _
    omega) a

end Library

/-! ## Binary descriptions of variable names -/

/-- These are formulas, not abbreviations or pointers. The step contexts
    append a binary digit to a recursively supplied name description. -/
structure NameTemplates where
  W : List Nat
  v : Nat
  base : Fm
  step : Bool → Form Bool
  once : ∀ i, Single (step i)

namespace NameTemplates
variable (t : NameTemplates)

def describe (t : NameTemplates) (x : Nat) : Fm :=
  if x = 0 then t.base else
    fill t.W t.v (t.step (decide (x % 2 = 1))) (describe t (x / 2)) bot
termination_by x
decreasing_by omega

def D : Nat :=
  t.base.len + skeleton t.W t.v (t.step false) + skeleton t.W t.v (t.step true)

private theorem step_bound (i : Bool) :
    skeleton t.W t.v (t.step i) ≤ t.D := by
  cases i <;> unfold D <;> omega

/-- The description uses at most a fixed number of symbols for each binary
    digit, including an end marker. -/
theorem bound_of_lt (x h : Nat) (hx : x < 2 ^ h) :
    (t.describe x).len ≤ t.D * (h + 1) := by
  induction h generalizing x with
  | zero =>
    have hz : x = 0 := by simpa using hx
    subst x
    rw [describe, if_pos rfl, Nat.mul_one]
    unfold D
    omega
  | succ h ih =>
    rw [describe, Nat.mul_succ]
    split
    · unfold D
      omega
    · rw [Nat.pow_succ] at hx
      have hs := ih (x / 2) (by omega)
      have hw := fill_bound t.W t.v _ (t.describe (x / 2)) bot
        (t.D * (h + 1)) 0 (t.once (decide (x % 2 = 1))) (by omega) (by omega)
      have := t.step_bound (decide (x % 2 = 1))
      omega

/-- In particular, this supplies the variable-size premise of `Library`. -/
theorem nameBound (x : Nat) : (t.describe x).len ≤ (2 * t.D) * varLen x := by
  have h := t.bound_of_lt x (x.log2 + 1) Nat.lt_log2_self
  have hl : x.log2 ≤ x := Nat.log2_le_self x
  rw [Nat.mul_comm 2, Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_left t.D (by unfold varLen; omega))

end NameTemplates
end SIT.Linear
