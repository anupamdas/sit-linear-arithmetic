import SIT.Slots
import SIT.Validity

/-!
# Finite predicates represented by register tables

The first digit table records addresses. The second one records the truth
bits. The four parameters are the radix, last place, and the two tables.
A bounded formula tests membership. A separate equality construction moves
its five inputs to any chosen variable names without capture.
-/

namespace SIT.FiniteSets
open Header DSL Semantics

def Elem (h e a b i : Nat) : Prop :=
  ∃ p ≤ e, Mark h e p ∧ Slot h a p i ∧ Slot h b p 1

/-- A single tuple of four natural numbers represents P on the entire
    interval from zero through n, including both endpoints. -/
theorem encode (n : Nat) (P : Nat → Prop) :
    ∃ h e a b, ∀ i ≤ n, Elem h e a b i ↔ P i := by
  classical
  let k := n + 1
  let bits := fun j => if P j then 1 else 0
  have hk : 0 < k := Nat.succ_pos n
  have hn : n + 1 < 2 ^ k := Nat.lt_two_pow_self
  have hi' : ∀ j < n + 1, id j < 2 ^ k :=
    fun _ hj => Nat.lt_trans hj hn
  have hb : ∀ j < n + 1, bits j < 2 ^ k := by
    intro j _
    unfold bits
    split <;> omega
  refine ⟨2 ^ k, (2 ^ k) ^ n, Coding.pack k (n+1) id,
    Coding.pack k (n+1) bits, ?_⟩
  intro i hi
  constructor
  · rintro ⟨p, _, hp, ha, hs⟩
    obtain ⟨j, hj, rfl⟩ := (mark_iff hk).mp hp
    have hji : i = j := (slot_iff hi' (Nat.lt_succ_of_le hj)).mp ha
    subst j
    have h := (slot_iff hb (Nat.lt_succ_of_le hi)).mp hs
    by_cases ht : P i
    · exact ht
    · simp [bits, ht] at h
  · intro h
    refine ⟨(2 ^ k) ^ i, Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hi,
      (mark_iff hk).mpr ⟨i, hi, rfl⟩, (slot_iff hi' (Nat.lt_succ_of_le hi)).mpr rfl,
      (slot_iff hb (Nat.lt_succ_of_le hi)).mpr ?_⟩
    simp [bits, h]

/-- Free variables 0 through 4 hold h, e, a, b and i. The place p has
    name 5. The slot and mark formulas reserve their own auxiliary names. -/
def formula : B :=
  .ex 5 1 (.conj (Slots.mark 0 1 5)
    (.conj (Slots.slot 0 2 (.var 5) (.var 4)) (Slots.slot 0 3 (.var 5) (.lit 1))))

theorem eval (τ : Arithmetic.Val) :
    formula.eval τ ↔ Elem (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) := by
  have hm (ρ : Arithmetic.Val) := Slots.mark_eval ρ
    (by decide : 0 < 50) (by decide : 1 < 50) (by decide : 5 < 50)
  have ha (ρ : Arithmetic.Val) := Slots.slot_eval ρ (p := .var 5) (d := .var 4)
    (by decide : 0 < 50) (by decide : 2 < 50) (by simp [Tm.vars]) (by simp [Tm.vars])
  have hb (ρ : Arithmetic.Val) := Slots.slot_eval ρ (p := .var 5) (d := .lit 1)
    (by decide : 0 < 50) (by decide : 3 < 50) (by simp [Tm.vars]) (by simp [Tm.vars])
  simp [formula, Elem, B.eval, Tm.eval, hm, ha, hb, Arithmetic.set]

theorem vars (j : Nat) (hj : j ∈ formula.vars) : j ∈ [0,1,2,3,4] := by
  have h : formula.vars.all (fun x => x ≤ 4) = true := by decide
  have hx : j ≤ 4 := by simpa using List.all_eq_true.mp h j hj
  simp
  omega

/-- A five-argument assignment with an arbitrary fixed value at other names. -/
def args {D : Type} (h e a b i : D) : Val D
  | 0 => h
  | 1 => e
  | 2 => a
  | 3 => b
  | _ => i

variable {D : Type} {M : Str D}

theorem correct (s : Standard M) (h e a b i : Nat) :
    M.sat (args (s.emb h) (s.emb e) (s.emb a) (s.emb b) (s.emb i)) formula.compile ↔
      Elem h e a b i := by
  refine Iff.trans (formula.correct s _ (args h e a b i) ?_) (eval _)
  intro j hj
  have hv := vars j hj
  simp at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## Passing five arguments by equality -/

private def bind (x y : Nat) (A : Fm) : Fm :=
  .all x (.imp (Form.eq x y) A)

private theorem bind_sat (M : Str D) (σ : Val D) (x y : Nat) (A : Fm)
    (hne : x ≠ y) :
    M.sat σ (bind x y A) ↔ M.sat (set σ x (σ y)) A := by
  simp [bind, Form.eq, Str.sat, Str.atomic, set_other (Ne.symm hne)]

private def move (k h e a b i : Nat) (A : Fm) : Fm :=
  bind k h (bind (k+1) e (bind (k+2) a (bind (k+3) b (bind (k+4) i A))))

private def put (σ : Val D) (k : Nat) (h e a b i : D) : Val D :=
  set (set (set (set (set σ k h) (k+1) e) (k+2) a) (k+3) b) (k+4) i

private theorem move_sat (M : Str D) (σ : Val D) (k h e a b i : Nat) (A : Fm)
    (sep : (h < k ∧ e < k ∧ a < k ∧ b < k ∧ i < k) ∨
           (k+4 < h ∧ k+4 < e ∧ k+4 < a ∧ k+4 < b ∧ k+4 < i)) :
    M.sat σ (move k h e a b i A) ↔
      M.sat (put σ k (σ h) (σ e) (σ a) (σ b) (σ i)) A := by
  simp (disch := omega) only [move, put, bind_sat, set_other]

private theorem move_wf {A : Fm} (ha : A.WF) (k h e a b i : Nat) :
    (move k h e a b i A).WF := ⟨trivial, trivial, trivial, trivial, trivial, ha⟩

private theorem move_fresh {A : Fm} {k h e a b i j : Nat}
    (hj : j ∉ [h,e,a,b,i])
    (ha : j ∉ [k,k+1,k+2,k+3,k+4] → A.Fresh j) :
    (move k h e a b i A).Fresh j := by
  simp only [move, bind, Form.eq, Form.Fresh, Atom.vars]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj ha ⊢
  by_cases h₀ : j = k
  · exact .inl h₀
  refine Or.inr ⟨⟨h₀, hj.1⟩, ?_⟩
  by_cases h₁ : j = k+1
  · exact .inl h₁
  refine Or.inr ⟨⟨h₁, hj.2.1⟩, ?_⟩
  by_cases h₂ : j = k+2
  · exact .inl h₂
  refine Or.inr ⟨⟨h₂, hj.2.2.1⟩, ?_⟩
  by_cases h₃ : j = k+3
  · exact .inl h₃
  refine Or.inr ⟨⟨h₃, hj.2.2.2.1⟩, ?_⟩
  by_cases h₄ : j = k+4
  · exact .inl h₄
  exact Or.inr ⟨⟨h₄, hj.2.2.2.2⟩, ha ⟨h₀,h₁,h₂,h₃,h₄⟩⟩

/-- First copy the five source values to fresh temporary variables. Then
    bind 0 through 4 to those copies. This works even for repeated names. -/
def test (h e a b i : Nat) : Fm :=
  let k := h + e + a + b + i + 5
  move k h e a b i (move 0 k (k+1) (k+2) (k+3) (k+4) formula.compile)

theorem test_wf (h e a b i : Nat) : (test h e a b i).WF :=
  move_wf (move_wf formula.wf _ _ _ _ _ _) _ _ _ _ _ _

theorem test_fresh {h e a b i j : Nat} (hj : j ∉ [h,e,a,b,i]) :
    (test h e a b i).Fresh j := by
  unfold test
  apply move_fresh hj
  intro hk
  apply move_fresh hk
  intro h₀
  exact formula.fresh (fun h => h₀ (vars j h))

theorem test_sat (M : Str D) (σ : Val D) (h e a b i : Nat) :
    M.sat σ (test h e a b i) ↔
      M.sat (args (σ h) (σ e) (σ a) (σ b) (σ i)) formula.compile := by
  let k := h + e + a + b + i + 5
  change M.sat σ (move k h e a b i
    (move 0 k (k+1) (k+2) (k+3) (k+4) formula.compile)) ↔ _
  rw [move_sat _ _ _ _ _ _ _ _ _ (Or.inl (by unfold k; omega)),
      move_sat _ _ _ _ _ _ _ _ _ (Or.inr (by unfold k; omega))]
  apply M.sat_free
  intro j hj
  have hm : j ∈ formula.vars := by
    by_cases he : j ∈ formula.vars
    · exact he
    · exact (hj (formula.fresh he)).elim
  have hv := vars j hm
  simp at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := omega) only [args, put, set_self, set_other]

theorem test_correct (s : Standard M) (σ : Val D) (h e a b i : Nat)
    {H E A B I : Nat} (hh : σ h = s.emb H) (he : σ e = s.emb E)
    (ha : σ a = s.emb A) (hb : σ b = s.emb B) (hi : σ i = s.emb I) :
    M.sat σ (test h e a b i) ↔ Elem H E A B I := by
  rw [test_sat, hh, he, ha, hb, hi]
  exact correct s H E A B I

end SIT.FiniteSets
