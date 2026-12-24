import SIT.StringArithmetic
import SIT.Combine

/-!
# Local arithmetic grammar for formula codes

The same grammar has two modes. Formula mode recognizes all prefix
formula words. Matrix mode admits only bounded formulas in which the
auxiliary variable 1 never occurs. Every recursive call has an explicit
strict upper bound given by the code currently being checked.
-/

namespace SIT.Grammar

open Words Combine StringArithmetic

def FormCode (n : Nat) : Prop := ∃ A : Fm, code A = n

def MatrixCode (n : Nat) : Prop :=
  ∃ A : Fm, code A = n ∧ A.bounded = true ∧ 1 ∉ A.vars

def vCode (i : Nat) := pack (varWord i)
def unary (d a : Nat) := d + 16 * a
def binary (d a b : Nat) := d + 16 * concat a b
def ternary (d a b c : Nat) := d + 16 * concat (concat a b) c

theorem vCode_pos (i : Nat) : 0 < vCode i := pack_pos _

theorem vCode_inj {i j : Nat} (h : vCode i = vCode j) : i = j :=
  ((var_prefix i j [] []).mp (by simpa using pack_inj h)).1

@[simp] theorem vCode_eq (i j : Nat) : vCode i = vCode j ↔ i = j :=
  ⟨vCode_inj, congrArg _⟩

theorem unary_lt (d a : Nat) (ha : 0 < a) : a < unary d a := by
  unfold unary
  omega

private theorem concat_ge (a b : Nat) (ha : 0 < a) : a ≤ concat a b ∧ b ≤ concat a b := by
  have hs : 0 < shift a := Nat.pow_pos (by decide)
  have ht := Nat.le_mul_of_pos_left (b - 1) hs
  unfold concat
  omega

theorem binary_lt (d a b : Nat) (ha : 0 < a) :
    a < binary d a b ∧ b < binary d a b := by
  have := concat_ge a b ha
  unfold binary
  omega

theorem ternary_lt (d a b c : Nat) (ha : 0 < a) :
    a < ternary d a b c ∧ b < ternary d a b c ∧ c < ternary d a b c := by
  have h₁ := concat_ge a b ha
  have h₂ := concat_ge (concat a b) c (concat_pos ha b)
  unfold ternary
  omega

@[simp] theorem binary_all (x : Nat) (A : Fm) :
    binary 11 (vCode x) (code A) = code (.all x A) := by
  simp only [binary, vCode, code, word, pack, digit, concat_pack]


@[simp] theorem binary_eq (x y : Nat) :
    binary 2 (vCode x) (vCode y) = code (.atom (.eq x y)) := by
  simp only [binary, vCode, code, word, atomWord, pack, digit, concat_pack]

@[simp] theorem unary_zero (x : Nat) :
    unary 3 (vCode x) = code (.atom (.zero x)) := rfl

@[simp] theorem binary_succ (x y : Nat) :
    binary 4 (vCode x) (vCode y) = code (.atom (.succ x y)) := by
  simp only [binary, vCode, code, word, atomWord, pack, digit, concat_pack]

@[simp] theorem ternary_add (x y z : Nat) :
    ternary 5 (vCode x) (vCode y) (vCode z) = code (.atom (.add x y z)) := by
  simp only [ternary, vCode, code, word, atomWord, pack, digit, concat_pack]

@[simp] theorem ternary_mul (x y z : Nat) :
    ternary 6 (vCode x) (vCode y) (vCode z) = code (.atom (.mul x y z)) := by
  simp only [ternary, vCode, code, word, atomWord, pack, digit, concat_pack]

@[simp] theorem binary_le (x y : Nat) :
    binary 7 (vCode x) (vCode y) = code (.atom (.le x y)) := by
  simp only [binary, vCode, code, word, atomWord, pack, digit, concat_pack]

@[simp] theorem binary_imp (A B : Fm) :
    binary 8 (code A) (code B) = code (.imp A B) := impCode_code A B

@[simp] theorem unary_neg (A : Fm) :
    unary 9 (code A) = code (.neg A) := rfl

@[simp] theorem binary_iff (A B : Fm) :
    binary 10 (code A) (code B) = code (.iff A B) := by
  simp only [binary, code, word, pack, digit, concat_pack]

@[simp] theorem ternary_bd (x y : Nat) (A : Fm) :
    ternary 12 (vCode x) (vCode y) (code A) = code (.bd x y A) := by
  simp only [ternary, vCode, code, word, pack, digit, concat_pack]

/-! ## Bounded numerical conditions -/

/-- The flag is true precisely in matrix mode. -/
def varOK (matrix : Bool) (v : Nat) : Prop :=
  IsVar v ∧ (matrix = true → v ≠ vCode 1)

def atomStep (matrix : Bool) (n : Nat) : Prop :=
  (∃ x < n, varOK matrix x ∧ n = unary 3 x) ∨
  (∃ x < n, ∃ y < n, varOK matrix x ∧ varOK matrix y ∧
    (n = binary 2 x y ∨ n = binary 4 x y ∨ n = binary 7 x y)) ∨
  (∃ x < n, ∃ y < n, ∃ z < n, varOK matrix x ∧ varOK matrix y ∧ varOK matrix z ∧
    (n = ternary 5 x y z ∨ n = ternary 6 x y z))

def step (matrix : Bool) (p : Nat → Prop) (n : Nat) : Prop :=
  atomStep matrix n ∨
  (∃ a < n, p a ∧ n = unary 9 a) ∨
  (∃ a < n, ∃ b < n, p a ∧ p b ∧ (n = binary 8 a b ∨ n = binary 10 a b)) ∨
  (matrix = false ∧ ∃ x < n, ∃ a < n, IsVar x ∧ p a ∧ n = binary 11 x a) ∨
  (∃ x < n, ∃ y < n, ∃ a < n, varOK matrix x ∧ varOK matrix y ∧
    (matrix = true → x ≠ y) ∧ p a ∧ n = ternary 12 x y a)

def formStep := step false
def matrixStep := step true

/-! ## Exactness of the atomic clauses -/

private def Good (r : Bool) (A : Fm) : Prop :=
  r = true → A.bounded = true ∧ 1 ∉ A.vars

private def Recognized (r : Bool) (n : Nat) : Prop :=
  ∃ A : Fm, code A = n ∧ Good r A

theorem varOK_iff (r : Bool) (v : Nat) :
    varOK r v ↔ ∃ x, v = vCode x ∧ (r = true → 1 ≠ x) := by
  constructor
  · rintro ⟨hv, h⟩
    obtain ⟨x, hx⟩ := (isVar_iff _).mp hv
    refine ⟨x, hx, ?_⟩
    intro hr he
    exact h hr (by rw [he]; exact hx)
  · rintro ⟨x, rfl, h⟩
    exact ⟨(isVar_iff _).mpr ⟨x, rfl⟩, fun hr he => h hr (vCode_inj he).symm⟩

private theorem variable_ok {r : Bool} {x : Nat} (h : r = true → 1 ≠ x) :
    varOK r (vCode x) := (varOK_iff _ _).mpr ⟨x, rfl, h⟩

private theorem atom_sound {r : Bool} {n : Nat} (h : atomStep r n) :
    Recognized r n := by
  rcases h with ⟨x, _, hx, h⟩ | ⟨x, _, y, _, hx, hy, h⟩ |
    ⟨x, _, y, _, z, _, hx, hy, hz, h⟩
  · obtain ⟨i, rfl, hi⟩ := (varOK_iff _ _).mp hx
    refine ⟨.atom (.zero i), by simpa using h.symm, ?_⟩
    intro hr
    simp [Form.bounded, Form.vars, Atom.vars, hi hr]
  · obtain ⟨i, rfl, hi⟩ := (varOK_iff _ _).mp hx
    obtain ⟨j, rfl, hj⟩ := (varOK_iff _ _).mp hy
    rcases h with h | h | h
    · refine ⟨.atom (.eq i j), by simpa using h.symm, ?_⟩
      intro hr; simp [Form.bounded, Form.vars, Atom.vars, hi hr, hj hr]
    · refine ⟨.atom (.succ i j), by simpa using h.symm, ?_⟩
      intro hr; simp [Form.bounded, Form.vars, Atom.vars, hi hr, hj hr]
    · refine ⟨.atom (.le i j), by simpa using h.symm, ?_⟩
      intro hr; simp [Form.bounded, Form.vars, Atom.vars, hi hr, hj hr]
  · obtain ⟨i, rfl, hi⟩ := (varOK_iff _ _).mp hx
    obtain ⟨j, rfl, hj⟩ := (varOK_iff _ _).mp hy
    obtain ⟨k, rfl, hk⟩ := (varOK_iff _ _).mp hz
    rcases h with h | h
    · refine ⟨.atom (.add i j k), by simpa using h.symm, ?_⟩
      intro hr; simp [Form.bounded, Form.vars, Atom.vars, hi hr, hj hr, hk hr]
    · refine ⟨.atom (.mul i j k), by simpa using h.symm, ?_⟩
      intro hr; simp [Form.bounded, Form.vars, Atom.vars, hi hr, hj hr, hk hr]

private theorem atom_complete {r : Bool} {a : Atom} (h : Good r (.atom a)) :
    atomStep r (code (.atom a)) := by
  have hv (x : Nat) (hx : x ∈ a.vars) : varOK r (vCode x) := by
    apply variable_ok
    intro hr he
    exact (h hr).2 (he.symm ▸ hx)
  cases a with
  | zero x =>
    rw [← unary_zero]
    exact .inl ⟨_, unary_lt 3 _ (vCode_pos x), hv x (by simp [Atom.vars]), rfl⟩
  | eq x y =>
    rw [← binary_eq]
    obtain ⟨hx, hy⟩ := binary_lt 2 _ (vCode y) (vCode_pos x)
    exact .inr (.inl ⟨_, hx, _, hy, hv x (by simp [Atom.vars]), hv y (by simp [Atom.vars]),
      .inl rfl⟩)
  | succ x y =>
    rw [← binary_succ]
    obtain ⟨hx, hy⟩ := binary_lt 4 _ (vCode y) (vCode_pos x)
    exact .inr (.inl ⟨_, hx, _, hy, hv x (by simp [Atom.vars]), hv y (by simp [Atom.vars]),
      .inr (.inl rfl)⟩)
  | le x y =>
    rw [← binary_le]
    obtain ⟨hx, hy⟩ := binary_lt 7 _ (vCode y) (vCode_pos x)
    exact .inr (.inl ⟨_, hx, _, hy, hv x (by simp [Atom.vars]), hv y (by simp [Atom.vars]),
      .inr (.inr rfl)⟩)
  | add x y z =>
    rw [← ternary_add]
    obtain ⟨hx, hy, hz⟩ := ternary_lt 5 _ (vCode y) (vCode z) (vCode_pos x)
    exact .inr (.inr ⟨_, hx, _, hy, _, hz, hv x (by simp [Atom.vars]), hv y (by simp [Atom.vars]),
      hv z (by simp [Atom.vars]), .inl rfl⟩)
  | mul x y z =>
    rw [← ternary_mul]
    obtain ⟨hx, hy, hz⟩ := ternary_lt 6 _ (vCode y) (vCode z) (vCode_pos x)
    exact .inr (.inr ⟨_, hx, _, hy, _, hz, hv x (by simp [Atom.vars]), hv y (by simp [Atom.vars]),
      hv z (by simp [Atom.vars]), .inr rfl⟩)


/-! ## One-step correctness for all constructors -/

private theorem step_sound {r : Bool} {n : Nat} (h : step r (Recognized r) n) :
    Recognized r n := by
  rcases h with ha | ⟨a, _, ⟨A, rfl, hA⟩, he⟩ |
    ⟨a, _, b, _, ⟨A, rfl, hA⟩, ⟨B, rfl, hB⟩, he⟩ |
    ⟨rfl, x, _, a, _, hx, ⟨A, rfl, _⟩, he⟩ |
    ⟨x, _, y, _, a, _, hx, hy, hxy, ⟨A, rfl, hA⟩, he⟩
  · exact atom_sound ha
  · exact ⟨.neg A, by simpa using he.symm, hA⟩
  · rcases he with he | he
    · refine ⟨.imp A B, by simpa using he.symm, ?_⟩
      intro hr
      simp [Form.bounded, Form.vars, (hA hr).1, (hA hr).2, (hB hr).1, (hB hr).2]
    · refine ⟨.iff A B, by simpa using he.symm, ?_⟩
      intro hr
      simp [Form.bounded, Form.vars, (hA hr).1, (hA hr).2, (hB hr).1, (hB hr).2]
  · obtain ⟨i, hi⟩ := (isVar_iff _).mp hx
    change x = vCode i at hi
    subst x
    exact ⟨.all i A, by simpa using he.symm, by simp [Good]⟩
  · obtain ⟨i, rfl, hi⟩ := (varOK_iff _ _).mp hx
    obtain ⟨j, rfl, hj⟩ := (varOK_iff _ _).mp hy
    refine ⟨.bd i j A, by simpa using he.symm, ?_⟩
    intro hr
    have hij : i ≠ j := fun h => hxy hr (congrArg vCode h)
    simp [Form.bounded, Form.vars, hij, hi hr, hj hr, (hA hr).1, (hA hr).2]

private theorem step_complete {r : Bool} {n : Nat} (h : Recognized r n) :
    step r (Recognized r) n := by
  obtain ⟨A, rfl, hA⟩ := h
  cases A with
  | atom a => exact .inl (atom_complete hA)
  | hole i => cases i
  | neg A =>
    rw [← unary_neg]
    exact .inr (.inl ⟨code A, unary_lt 9 _ (pack_pos _), ⟨A, rfl, hA⟩, rfl⟩)
  | imp A B =>
    rw [← binary_imp]
    obtain ⟨ha, hb⟩ := binary_lt 8 (code A) (code B) (pack_pos _)
    refine .inr (.inr (.inl ⟨_, ha, _, hb, ⟨A, rfl, ?_⟩, ⟨B, rfl, ?_⟩, .inl rfl⟩))
    all_goals
      intro hr
      have hh := hA hr
      simp only [Form.bounded, Bool.and_eq_true, Form.vars, List.mem_append, not_or] at hh
    · exact ⟨hh.1.1, hh.2.1⟩
    · exact ⟨hh.1.2, hh.2.2⟩
  | iff A B =>
    rw [← binary_iff]
    obtain ⟨ha, hb⟩ := binary_lt 10 (code A) (code B) (pack_pos _)
    refine .inr (.inr (.inl ⟨_, ha, _, hb, ⟨A, rfl, ?_⟩, ⟨B, rfl, ?_⟩, .inr rfl⟩))
    all_goals
      intro hr
      have hh := hA hr
      simp only [Form.bounded, Bool.and_eq_true, Form.vars, List.mem_append, not_or] at hh
    · exact ⟨hh.1.1, hh.2.1⟩
    · exact ⟨hh.1.2, hh.2.2⟩
  | all x A =>
    have hr : r = false := by
      cases r with
      | false => rfl
      | true => have hbad := (hA rfl).1; cases hbad
    subst r
    rw [← binary_all]
    obtain ⟨hx, ha⟩ := binary_lt 11 _ (code A) (vCode_pos x)
    exact .inr (.inr (.inr (.inl ⟨rfl, _, hx, _, ha, (isVar_iff _).mpr ⟨x, rfl⟩,
      ⟨A, rfl, by simp [Good]⟩, rfl⟩)))
  | bd x y A =>
    rw [← ternary_bd]
    obtain ⟨hx, hy, ha⟩ := ternary_lt 12 _ (vCode y) (code A) (vCode_pos x)
    have hb (hr : r = true) : (x ≠ y ∧ A.bounded = true) ∧
        (1 ≠ x ∧ 1 ≠ y ∧ 1 ∉ A.vars) := by
      simpa only [Form.bounded, Bool.and_eq_true, bne_iff_ne, Form.vars,
        List.mem_cons, not_or] using hA hr
    exact .inr (.inr (.inr (.inr ⟨_, hx, _, hy, _, ha,
      variable_ok (fun hr => (hb hr).2.1), variable_ok (fun hr => (hb hr).2.2.1),
      fun hr he => (hb hr).1.1 (vCode_inj he),
      ⟨A, rfl, fun hr => ⟨(hb hr).1.2, (hb hr).2.2.2⟩⟩, rfl⟩)))

private theorem one_step (r : Bool) (n : Nat) :
    Recognized r n ↔ step r (Recognized r) n :=
  ⟨step_complete, step_sound⟩

theorem form_iff (n : Nat) : FormCode n ↔ formStep FormCode n := by
  have e : Recognized false = FormCode := by
    funext m
    simp [Recognized, FormCode, Good]
  simpa only [e, formStep] using one_step false n

theorem matrix_iff (n : Nat) : MatrixCode n ↔ matrixStep MatrixCode n := by
  have e : Recognized true = MatrixCode := by
    funext m
    simp [Recognized, MatrixCode, Good]
  simpa only [e, matrixStep] using one_step true n

/-! ## Strict locality and uniqueness by complete induction -/

private theorem step_mono {r : Bool} {n : Nat} {p q : Nat → Prop}
    (h : ∀ i < n, p i → q i) : step r p n → step r q n := by
  rintro (ha | ⟨a, ha, pa, e⟩ | ⟨a, ha, b, hb, pa, pb, e⟩ |
    ⟨hr, x, hx, a, ha, vx, pa, e⟩ | ⟨x, hx, y, hy, a, ha, vx, vy, ne, pa, e⟩)
  · exact .inl ha
  · exact .inr (.inl ⟨a, ha, h a ha pa, e⟩)
  · exact .inr (.inr (.inl ⟨a, ha, b, hb, h a ha pa, h b hb pb, e⟩))
  · exact .inr (.inr (.inr (.inl ⟨hr, x, hx, a, ha, vx, h a ha pa, e⟩)))
  · exact .inr (.inr (.inr (.inr ⟨x, hx, y, hy, a, ha, vx, vy, ne, h a ha pa, e⟩)))

theorem step_local (r : Bool) {n : Nat} {p q : Nat → Prop}
    (h : ∀ i < n, p i ↔ q i) : step r p n ↔ step r q n :=
  ⟨step_mono (fun i hi => (h i hi).mp), step_mono (fun i hi => (h i hi).mpr)⟩

theorem form_local {n : Nat} {p q : Nat → Prop}
    (h : ∀ i < n, p i ↔ q i) : formStep p n ↔ formStep q n :=
  step_local false h

theorem matrix_local {n : Nat} {p q : Nat → Prop}
    (h : ∀ i < n, p i ↔ q i) : matrixStep p n ↔ matrixStep q n :=
  step_local true h

theorem form_unique {p : Nat → Prop} (hp : ∀ n, p n ↔ formStep p n) (n : Nat) :
    p n ↔ FormCode n := by
  induction n using Nat.strongRecOn with
  | ind n ih => exact (hp n).trans ((form_local ih).trans (form_iff n).symm)

theorem matrix_unique {p : Nat → Prop} (hp : ∀ n, p n ↔ matrixStep p n) (n : Nat) :
    p n ↔ MatrixCode n := by
  induction n using Nat.strongRecOn with
  | ind n ih => exact (hp n).trans ((matrix_local ih).trans (matrix_iff n).symm)

end SIT.Grammar
