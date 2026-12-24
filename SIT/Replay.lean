import Std

/-!
# Linear replay of unshared Hilbert proofs

A proof is a chronological list of formulas. A rule can use any earlier
line, but each occurrence contributes its full weight. An attached
implication is paid for once when its source implication occurs. The
modus ponens steps that later use it each pay only for their conclusion.
-/

namespace SIT.Replay

/-- The deductive vocabulary needed for the replay argument. -/
structure Calculus (F V : Type) where
  ax : F → Prop
  imp : F → F → F
  all : V → F → F
  imp_inj : ∀ {a b c d}, imp a b = imp c d → a = c ∧ b = d

variable {F V G U : Type}

/-- A single line justified by a Hilbert axiom, modus ponens, or generalization.
    The list Γ contains previously available lines. -/
inductive Step (C : Calculus F V) (Γ : List F) : F → Prop where
  | ax {a : F} (ha : C.ax a) : Step C Γ a
  | mp {a b : F} (ha : a ∈ Γ) (hab : C.imp a b ∈ Γ) : Step C Γ b
  | gen {a : F} (x : V) (ha : a ∈ Γ) : Step C Γ (C.all x a)

/-- An unshared chronological derivation, with Γ already available. -/
inductive Derivation (C : Calculus F V) (Γ : List F) : List F → Prop where
  | nil : Derivation C Γ []
  | snoc {p : List F} {a : F} (d : Derivation C Γ p)
      (s : Step C (Γ ++ p) a) : Derivation C Γ (p ++ [a])

/-- Cost counts every formula occurrence independently. -/
def cost (w : F → Nat) : List F → Nat
  | [] => 0
  | a :: p => w a + cost w p

@[simp] theorem cost_nil (w : F → Nat) : cost w [] = 0 := rfl

@[simp] theorem cost_single (w : F → Nat) (a : F) : cost w [a] = w a := by
  simp [cost]

@[simp] theorem cost_append (w : F → Nat) (p q : List F) :
    cost w (p ++ q) = cost w p + cost w q := by
  induction p with
  | nil => simp
  | cons a p ih => simp [cost, ih, Nat.add_assoc]

/-- A bounded proof segment whose last line is a specified formula. -/
def Block (C : Calculus F V) (w : F → Nat) (Γ : List F) (a : F) (n : Nat) : Prop :=
  ∃ r, Derivation C Γ (r ++ [a]) ∧ cost w (r ++ [a]) ≤ n

/-- All assumptions about the local arithmetic construction. No source-proof
    transformation is assumed. The attachment bound is charged to the
    implication in the source proof. -/
structure Local (S : Calculus F V) (T : Calculus G U)
    (w : F → Nat) (v : G → Nat) (L : F → G) (K : Nat) : Prop where
  line : ∀ a, v (L a) ≤ K * w a
  ax : ∀ a, S.ax a → Block T v [] (L a) (K * w a)
  gen : ∀ x a, Block T v [L a] (L (S.all x a)) (K * w (S.all x a))
  attach : ∀ a b, Block T v [L (S.imp a b)] (T.imp (L a) (L b)) (K * w (S.imp a b))

variable {C : Calculus F V} {Γ Δ p q : List F} {a b : F}
    {w : F → Nat} {n m : Nat}

theorem Step.weaken (s : Step C Γ a) (incl : ∀ z ∈ Γ, z ∈ Δ) : Step C Δ a := by
  cases s with
  | ax h => exact .ax h
  | mp ha hab => exact .mp (incl _ ha) (incl _ hab)
  | gen x ha => exact .gen x (incl _ ha)

theorem Derivation.weaken (d : Derivation C Γ p) (incl : ∀ z ∈ Γ, z ∈ Δ) :
    Derivation C Δ p := by
  induction d with
  | nil => exact .nil
  | snoc d s ih =>
    apply ih.snoc
    apply s.weaken
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact List.mem_append.mpr (.inl (incl z h))
    · exact List.mem_append.mpr (.inr h)

theorem Derivation.single (s : Step C Γ a) : Derivation C Γ [a] := by
  exact Derivation.snoc (p := []) .nil (by simpa using s)

theorem Derivation.append (d : Derivation C Γ p) (e : Derivation C (Γ ++ p) q) :
    Derivation C Γ (p ++ q) := by
  induction e with
  | nil => simpa using d
  | @snoc r x e s ih =>
    have h : Step C (Γ ++ (p ++ r)) x := by simpa using s
    simpa using ih.snoc h

theorem Derivation.append_independent (d : Derivation C Γ p) (e : Derivation C Γ q) :
    Derivation C Γ (p ++ q) :=
  d.append (e.weaken fun _ hz => List.mem_append.mpr (.inl hz))

/-- Truncate a derivation at any occurrence of a requested line. -/
theorem Derivation.mem_final (d : Derivation C Γ p) (ha : a ∈ p) :
    ∃ r s, p = (r ++ [a]) ++ s ∧ Derivation C Γ (r ++ [a]) := by
  induction d with
  | nil => simp at ha
  | @snoc r x d step ih =>
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨r', s', eq, dr⟩ := ih h
      exact ⟨r', s' ++ [x], by simp [eq], dr⟩
    · have eq : a = x := by simpa using h
      subst x
      exact ⟨r, [], by simp, d.snoc step⟩

theorem Derivation.block (d : Derivation C Γ p) (w : F → Nat) (ha : a ∈ p) :
    Block C w Γ a (cost w p) := by
  obtain ⟨r, s, eq, dr⟩ := d.mem_final ha
  refine ⟨r, dr, ?_⟩
  rw [eq, cost_append w (r ++ [a]) s]
  exact Nat.le_add_right _ _

theorem Block.mono (h : Block C w Γ a n) (le : n ≤ m) : Block C w Γ a m := by
  obtain ⟨r, dr, hr⟩ := h
  exact ⟨r, dr, Nat.le_trans hr le⟩

theorem Block.weaken (h : Block C w Γ a n) (incl : ∀ z ∈ Γ, z ∈ Δ) :
    Block C w Δ a n := by
  obtain ⟨r, dr, hr⟩ := h
  exact ⟨r, dr.weaken incl, hr⟩

theorem Block.single (s : Step C Γ a) (le : w a ≤ n) : Block C w Γ a n :=
  ⟨[], Derivation.single s, by simpa using le⟩

/-- Append an explicit ending block at its own cost. -/
theorem Derivation.finish (d : Derivation C Γ p) (tail : Block C w (Γ ++ p) b n) :
    Block C w Γ b (cost w p + n) := by
  obtain ⟨r, dr, hr⟩ := tail
  refine ⟨p ++ r, ?_, ?_⟩
  · simpa using d.append dr
  · rw [List.append_assoc, cost_append]
    exact Nat.add_le_add_left hr _

variable {S : Calculus F V} {T : Calculus G U} {v : G → Nat} {L : F → G} {K : Nat}

/-- In addition to lifting each line, keep a usable implication for each
    implication line. Membership permits any number of later references. -/
structure Ready (S : Calculus F V) (T : Calculus G U) (L : F → G)
    (p : List F) (r : List G) : Prop where
  lifted : ∀ a ∈ p, L a ∈ r
  attached : ∀ a b, S.imp a b ∈ p → T.imp (L a) (L b) ∈ r

variable {r : List G}

/-- One source inference. In particular the MP case only writes L b. -/
theorem Local.primary (h : Local S T w v L K) (ready : Ready S T L p r)
    (s : Step S p a) : Block T v r (L a) (K * w a) := by
  cases s with
  | ax ha => exact (h.ax _ ha).weaken (by simp)
  | mp hu huv =>
    exact Block.single (.mp (ready.lifted _ hu) (ready.attached _ _ huv)) (h.line _)
  | gen x hu =>
    apply (h.gen x _).weaken
    simpa using ready.lifted _ hu

/-- Include the one-time expense for an implication. Uniqueness of its
    top-level decomposition suffices even when the line is used repeatedly. -/
theorem Local.extend (h : Local S T w v L K) (ready : Ready S T L p r)
    (s : Step S p a) :
    ∃ t, Derivation T r t ∧ cost v t ≤ 2 * K * w a ∧ Ready S T L (p ++ [a]) (r ++ t) := by
  obtain ⟨q, dq, hq⟩ := h.primary ready s
  have ins : L a ∈ r ++ (q ++ [L a]) := by simp
  by_cases hex : ∃ x y, a = S.imp x y
  · obtain ⟨x, y, rfl⟩ := hex
    have extra := (h.attach x y).weaken (Δ := r ++ (q ++ [L (S.imp x y)])) (by simp)
    obtain ⟨u, du, hu⟩ := extra
    refine ⟨_, dq.append du, ?_, ?_, ?_⟩
    · rw [cost_append, Nat.mul_assoc, Nat.two_mul]
      exact Nat.add_le_add hq hu
    · intro z hz
      rcases List.mem_append.mp hz with hold | hnew
      · exact List.mem_append.mpr (.inl (ready.lifted z hold))
      · have eq : z = S.imp x y := by simpa using hnew
        subst z
        simp
    · intro i j hij
      rcases List.mem_append.mp hij with hold | hnew
      · exact List.mem_append.mpr (.inl (ready.attached i j hold))
      · have eq : S.imp i j = S.imp x y := by simpa using hnew
        obtain ⟨rfl, rfl⟩ := S.imp_inj eq
        simp
  · refine ⟨_, dq, ?_, ?_, ?_⟩
    · rw [Nat.mul_assoc, Nat.two_mul]
      exact Nat.le_trans hq (Nat.le_add_right _ _)
    · intro z hz
      rcases List.mem_append.mp hz with hold | hnew
      · exact List.mem_append.mpr (.inl (ready.lifted z hold))
      · have eq : z = a := by simpa using hnew
        subst z
        exact ins
    · intro i j hij
      rcases List.mem_append.mp hij with hold | hnew
      · exact List.mem_append.mpr (.inl (ready.attached i j hold))
      · have eq : S.imp i j = a := by simpa using hnew
        exact False.elim (hex ⟨i, j, eq.symm⟩)

/-- Replay with arbitrary compatible preceding lists. The cost bound
    counts only the new target lines. -/
theorem replay_under (h : Local S T w v L K) (ready : Ready S T L Γ r)
    (d : Derivation S Γ p) :
    ∃ t, Derivation T r t ∧ cost v t ≤ 2 * K * cost w p ∧
      Ready S T L (Γ ++ p) (r ++ t) := by
  induction d with
  | nil => exact ⟨[], .nil, by simp, by simpa using ready⟩
  | snoc d s ih =>
    obtain ⟨u, du, hu, ru⟩ := ih
    obtain ⟨t, dt, ht, rt⟩ := h.extend ru s
    refine ⟨_, du.append dt, ?_, ?_⟩
    · rw [cost_append, cost_append, cost_single, Nat.mul_add]
      exact Nat.add_le_add hu ht
    · simpa using rt

/-- The closed replay theorem for an entire flat proof. -/
theorem replay (h : Local S T w v L K) (d : Derivation S [] p) :
    ∃ t, Derivation T [] t ∧ cost v t ≤ 2 * K * cost w p ∧ ∀ a ∈ p, L a ∈ t := by
  have empty : Ready S T L [] [] := ⟨by simp, by simp⟩
  obtain ⟨t, dt, ht, rt⟩ := replay_under h empty d
  exact ⟨t, dt, ht, by simpa using rt.lifted⟩

/-- A separate fixed-cost inference changes the lifted conclusion to the
    desired target, for example to the chosen numeralwise assertion of provability. -/
theorem replay_to {b : G} (h : Local S T w v L K) (d : Derivation S [] p)
    (ha : a ∈ p) (tail : Block T v [L a] b n) :
    Block T v [] b (2 * K * cost w p + n) := by
  obtain ⟨t, dt, ht, mem⟩ := replay h d
  have sub : ∀ z ∈ [L a], z ∈ ([] : List G) ++ t := by simpa using mem a ha
  exact (dt.finish (tail.weaken sub)).mono (Nat.add_le_add_right ht n)

end SIT.Replay
