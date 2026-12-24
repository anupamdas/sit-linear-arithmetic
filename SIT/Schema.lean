import SIT.StringArithmetic
import SIT.Grammar

/-!
# Bounded recognition of axiom instances

Arguments of a scheme are packed words bounded by the candidate code.
Repeated occurrences of a parameter use the same number. Variable
inequalities are tested on the packed words. The only unrolling over
a fixed list is membership in the finite arithmetic base.
-/

namespace SIT.Schema
open Words Combine StringArithmetic Grammar

def AxCode (n : Nat) : Prop :=
  ∃ A : Fm, code A = n ∧ Ax Arithmetic.base Empty A

def someName (n : Nat) (P : Nat → Prop) : Prop := ∃ v ≤ n, IsVar v ∧ P v
def someForm (n : Nat) (P : Nat → Prop) : Prop := ∃ a ≤ n, FormCode a ∧ P a
def someMatrix (n : Nat) (P : Nat → Prop) : Prop := ∃ a ≤ n, MatrixCode a ∧ P a

private theorem bind_name (n : Nat) (P : Nat → Prop) :
    someName n P ↔ ∃ i, vCode i ≤ n ∧ P (vCode i) := by
  constructor
  · rintro ⟨v,hv,hvar,hp⟩
    obtain ⟨i,rfl⟩ := (isVar_iff v).mp hvar
    exact ⟨i,hv,hp⟩
  · rintro ⟨i,hi,hp⟩
    exact ⟨_,hi,(isVar_iff _).mpr ⟨i,rfl⟩,hp⟩

private theorem bind_form (n : Nat) (P : Nat → Prop) :
    someForm n P ↔ ∃ a : Fm, code a ≤ n ∧ P (code a) := by
  constructor
  · rintro ⟨v,hv,⟨a,rfl⟩,hp⟩
    exact ⟨a,hv,hp⟩
  · rintro ⟨a,ha,hp⟩
    exact ⟨_,ha,⟨a,rfl⟩,hp⟩

private theorem bind_matrix (n : Nat) (P : Nat → Prop) :
    someMatrix n P ↔ ∃ a : Fm, code a ≤ n ∧ a.bounded = true ∧ 1 ∉ a.vars ∧ P (code a) := by
  constructor
  · rintro ⟨v,hv,⟨a,rfl,hb,hf⟩,hp⟩
    exact ⟨a,hv,hb,hf,hp⟩
  · rintro ⟨a,ha,hb,hf,hp⟩
    exact ⟨_,ha,⟨a,rfl,hb,hf⟩,hp⟩

private theorem shorter {u v : List Tok} (h : u.length < v.length) : pack u ≤ pack v := by
  apply Nat.le_trans (Nat.le_of_lt (pack_bounds u).2)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 4 * u.length + 1 ≤ 4 * v.length))
    (pack_bounds v).1

private theorem name_le {i : Nat} {a : Fm} (h : varLen i < a.len) : vCode i ≤ code a :=
  shorter (by simpa using h : (varWord i).length < (word a).length)

private theorem form_le {a b : Fm} (h : a.len < b.len) : code a ≤ code b :=
  shorter (by simpa using h : (word a).length < (word b).length)

/-! ## Numerical constructors -/

def eqC := binary 2
def zeroC := unary 3
def succC := binary 4
def addC := ternary 5
def mulC := ternary 6
def leC := binary 7
def impC := binary 8
def negC := unary 9
def iffC := binary 10
def allC := binary 11
def bdC := ternary 12
def exC (x a : Nat) := negC (allC x (negC a))
def conjC (a b : Nat) := negC (impC a (negC b))
def indC (a : Nat) :=
  impC (conjC (allC 17 (impC (zeroC 17) a))
    (allC 272 (impC (allC 17 (impC (eqC 17 272) a))
      (allC 17 (impC (succC 272 17) a))))) (allC 17 a)

private theorem eqC_code (x : Nat) (y : Nat) :
    eqC (vCode x) (vCode y) = code (.atom (.eq x y)) := by
  simp only [eqC, binary, vCode, code, word, atomWord, pack, digit, concat_pack]

private theorem zeroC_code (x : Nat) :
    zeroC (vCode x) = code (.atom (.zero x)) := by
  simp only [zeroC, unary, vCode, code, word, atomWord, pack, digit, concat_pack]

private theorem succC_code (x : Nat) (y : Nat) :
    succC (vCode x) (vCode y) = code (.atom (.succ x y)) := by
  simp only [succC, binary, vCode, code, word, atomWord, pack, digit, concat_pack]

private theorem addC_code (x : Nat) (y : Nat) (z : Nat) :
    addC (vCode x) (vCode y) (vCode z) = code (.atom (.add x y z)) := by
  simp only [addC, ternary, vCode, code, word, atomWord, pack, digit, concat_pack]

private theorem mulC_code (x : Nat) (y : Nat) (z : Nat) :
    mulC (vCode x) (vCode y) (vCode z) = code (.atom (.mul x y z)) := by
  simp only [mulC, ternary, vCode, code, word, atomWord, pack, digit, concat_pack]

private theorem leC_code (x : Nat) (y : Nat) :
    leC (vCode x) (vCode y) = code (.atom (.le x y)) := by
  simp only [leC, binary, vCode, code, word, atomWord, pack, digit, concat_pack]

private theorem impC_code (A : Fm) (B : Fm) :
    impC (code A) (code B) = code (.imp A B) := by
  simp only [impC, binary, code, word, pack, digit, concat_pack]

private theorem negC_code (A : Fm) :
    negC (code A) = code (.neg A) := by
  simp only [negC, unary, code, word, pack, digit, concat_pack]

private theorem iffC_code (A : Fm) (B : Fm) :
    iffC (code A) (code B) = code (.iff A B) := by
  simp only [iffC, binary, code, word, pack, digit, concat_pack]

private theorem allC_code (x : Nat) (A : Fm) :
    allC (vCode x) (code A) = code (.all x A) := by
  simp only [allC, binary, vCode, code, word, pack, digit, concat_pack]

private theorem bdC_code (x : Nat) (y : Nat) (A : Fm) :
    bdC (vCode x) (vCode y) (code A) = code (.bd x y A) := by
  simp only [bdC, ternary, vCode, code, word, pack, digit, concat_pack]

private theorem exC_code (x : Nat) (A : Fm) :
    exC (vCode x) (code A) = code (Form.ex x A) := by
  simp only [exC, negC_code, allC_code, Form.ex]

private theorem conjC_code (A B : Fm) :
    conjC (code A) (code B) = code (Form.conj A B) := by
  simp only [conjC, negC_code, impC_code, Form.conj]

private theorem indC_code (A : Fm) : indC (code A) = code A.inductionAx := by
  simp only [indC, show 17 = vCode 0 from rfl, show 272 = vCode 1 from rfl,
    zeroC_code, eqC_code, succC_code, allC_code, impC_code, conjC_code]
  rfl

/-! ## Bounded pattern tests -/

def kCase (n : Nat) : Prop :=
  someForm n fun A => someForm n fun B =>
    impC A (impC B A) = n

def sCase (n : Nat) : Prop :=
  someForm n fun A => someForm n fun B => someForm n fun C =>
    impC (impC A (impC B C)) (impC (impC A B) (impC A C)) = n

def clCase (n : Nat) : Prop :=
  someForm n fun A => someForm n fun B =>
    impC (impC (negC A) (negC B)) (impC B A) = n

def iLCase (n : Nat) : Prop :=
  someForm n fun A => someForm n fun B =>
    impC (iffC A B) (impC A B) = n

def iRCase (n : Nat) : Prop :=
  someForm n fun A => someForm n fun B =>
    impC (iffC A B) (impC B A) = n

def iICase (n : Nat) : Prop :=
  someForm n fun A => someForm n fun B =>
    impC (impC A B) (impC (impC B A) (iffC A B)) = n

def propositional (n : Nat) : Prop :=
  kCase n ∨
  sCase n ∨
  clCase n ∨
  iLCase n ∨
  iRCase n ∨
  iICase n

def distCase (n : Nat) : Prop :=
  someName n fun x => someForm n fun A => someForm n fun B =>
    impC (allC x (impC A B)) (impC (allC x A) (allC x B)) = n

def tCase (n : Nat) : Prop :=
  someName n fun x => someForm n fun A =>
    impC (allC x A) A = n

def fourCase (n : Nat) : Prop :=
  someName n fun x => someForm n fun A =>
    impC (allC x A) (allC x (allC x A)) = n

def commCase (n : Nat) : Prop :=
  someName n fun x => someName n fun y => someForm n fun A =>
    impC (allC x (allC y A)) (allC y (allC x A)) = n

def fiveCase (n : Nat) : Prop :=
  someName n fun x => someForm n fun A =>
    impC (negC (allC x A)) (allC x (negC (allC x A))) = n

def quantifier (n : Nat) : Prop :=
  distCase n ∨
  tCase n ∨
  fourCase n ∨
  commCase n ∨
  fiveCase n

def eqReflCase (n : Nat) : Prop :=
  someName n fun x =>
    eqC x x = n

def eqSymmCase (n : Nat) : Prop :=
  someName n fun x => someName n fun y =>
    impC (eqC x y) (eqC y x) = n

def eqTransCase (n : Nat) : Prop :=
  someName n fun x => someName n fun y => someName n fun z =>
    impC (eqC x y) (impC (eqC y z) (eqC x z)) = n

def denCase (n : Nat) : Prop :=
  someName n fun x => someName n fun y =>
    x ≠ y ∧ exC x (eqC x y) = n

def ax12Case (n : Nat) : Prop :=
  someName n fun x => someName n fun y => someForm n fun A =>
    impC (eqC x y) (impC (allC y A) (allC x (impC (eqC x y) A))) = n

def bdCase (n : Nat) : Prop :=
  someName n fun x => someName n fun y => someForm n fun A =>
    x ≠ y ∧ iffC (bdC x y A) (allC x (impC (leC x y) A)) = n

def indCase (n : Nat) : Prop :=
  someMatrix n fun A =>
    indC A = n

def other (n : Nat) : Prop :=
  eqReflCase n ∨
  eqSymmCase n ∨
  eqTransCase n ∨
  denCase n ∨
  ax12Case n ∨
  bdCase n ∨
  indCase n

def congr_zeroCase (n : Nat) : Prop :=
  someName n fun x => someName n fun y =>
    impC (eqC x y) (impC (zeroC x) (zeroC y)) = n

def congr_succLCase (n : Nat) : Prop :=
  someName n fun z => someName n fun x => someName n fun y =>
    impC (eqC x y) (impC (succC x z) (succC y z)) = n

def congr_succRCase (n : Nat) : Prop :=
  someName n fun z => someName n fun x => someName n fun y =>
    impC (eqC x y) (impC (succC z x) (succC z y)) = n

def congr_leLCase (n : Nat) : Prop :=
  someName n fun z => someName n fun x => someName n fun y =>
    impC (eqC x y) (impC (leC x z) (leC y z)) = n

def congr_leRCase (n : Nat) : Prop :=
  someName n fun z => someName n fun x => someName n fun y =>
    impC (eqC x y) (impC (leC z x) (leC z y)) = n

def congr_addLCase (n : Nat) : Prop :=
  someName n fun z => someName n fun t => someName n fun x => someName n fun y =>
    impC (eqC x y) (impC (addC x z t) (addC y z t)) = n

def congr_addMCase (n : Nat) : Prop :=
  someName n fun z => someName n fun t => someName n fun x => someName n fun y =>
    impC (eqC x y) (impC (addC z x t) (addC z y t)) = n

def congr_addRCase (n : Nat) : Prop :=
  someName n fun z => someName n fun t => someName n fun x => someName n fun y =>
    impC (eqC x y) (impC (addC z t x) (addC z t y)) = n

def congr_mulLCase (n : Nat) : Prop :=
  someName n fun z => someName n fun t => someName n fun x => someName n fun y =>
    impC (eqC x y) (impC (mulC x z t) (mulC y z t)) = n

def congr_mulMCase (n : Nat) : Prop :=
  someName n fun z => someName n fun t => someName n fun x => someName n fun y =>
    impC (eqC x y) (impC (mulC z x t) (mulC z y t)) = n

def congr_mulRCase (n : Nat) : Prop :=
  someName n fun z => someName n fun t => someName n fun x => someName n fun y =>
    impC (eqC x y) (impC (mulC z t x) (mulC z t y)) = n

def congruence (n : Nat) : Prop :=
  congr_zeroCase n ∨
  congr_succLCase n ∨
  congr_succRCase n ∨
  congr_leLCase n ∨
  congr_leRCase n ∨
  congr_addLCase n ∨
  congr_addMCase n ∨
  congr_addRCase n ∨
  congr_mulLCase n ∨
  congr_mulMCase n ∨
  congr_mulRCase n

def vac_eqCase (n : Nat) : Prop :=
  someName n fun y => someName n fun z => someName n fun x =>
    (x ≠ y ∧ x ≠ z) ∧ impC (eqC y z) (allC x (eqC y z)) = n

def vac_zeroCase (n : Nat) : Prop :=
  someName n fun y => someName n fun x =>
    (x ≠ y) ∧ impC (zeroC y) (allC x (zeroC y)) = n

def vac_succCase (n : Nat) : Prop :=
  someName n fun y => someName n fun z => someName n fun x =>
    (x ≠ y ∧ x ≠ z) ∧ impC (succC y z) (allC x (succC y z)) = n

def vac_addCase (n : Nat) : Prop :=
  someName n fun y => someName n fun z => someName n fun t => someName n fun x =>
    (x ≠ y ∧ x ≠ z ∧ x ≠ t) ∧ impC (addC y z t) (allC x (addC y z t)) = n

def vac_mulCase (n : Nat) : Prop :=
  someName n fun y => someName n fun z => someName n fun t => someName n fun x =>
    (x ≠ y ∧ x ≠ z ∧ x ≠ t) ∧ impC (mulC y z t) (allC x (mulC y z t)) = n

def vac_leCase (n : Nat) : Prop :=
  someName n fun y => someName n fun z => someName n fun x =>
    (x ≠ y ∧ x ≠ z) ∧ impC (leC y z) (allC x (leC y z)) = n

def vacuity (n : Nat) : Prop :=
  vac_eqCase n ∨
  vac_zeroCase n ∨
  vac_succCase n ∨
  vac_addCase n ∨
  vac_mulCase n ∨
  vac_leCase n

def baseCase (n : Nat) : Prop :=
  Arithmetic.base.any (fun a => code a == n) = true

def unroll (n : Nat) : Prop :=
  propositional n ∨ quantifier n ∨ other n ∨ congruence n ∨ vacuity n ∨ baseCase n

/-! Each case is normalized by taking the primitive code constructors
back to formulas. The bounds are proved from the lengths of the
constituents, including the variables in atomic side conditions. -/

local macro "reduce_case" : tactic =>
  `(tactic| simp only [bind_name, bind_form, bind_matrix, Ne, vCode_eq, eqC_code,
    zeroC_code, succC_code, leC_code, addC_code, mulC_code, negC_code, impC_code,
    allC_code, iffC_code, exC_code, bdC_code, indC_code])

local macro "size_bound" : tactic =>
  `(tactic| (simp only [Form.len, Form.eq, Form.ex, Form.inductionAx, Form.conj,
    Coord.fill, Atom.len, Atom.vars, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, varLen] <;> omega))


set_option maxHeartbeats 1200000 in
theorem to_unroll (n : Nat) (h : AxCode n) : unroll n := by
  obtain ⟨A,rfl,ha⟩ := h
  unfold unroll propositional quantifier other congruence vacuity
  cases ha with
  | k A B =>
    left; left
    unfold kCase
    reduce_case
    refine ⟨A, form_le ?_, B, form_le ?_, rfl⟩
    all_goals size_bound
  | s A B C =>
    left; right; left
    unfold sCase
    reduce_case
    refine ⟨A, form_le ?_, B, form_le ?_, C, form_le ?_, rfl⟩
    all_goals size_bound
  | cl A B =>
    left; right; right; left
    unfold clCase
    reduce_case
    refine ⟨A, form_le ?_, B, form_le ?_, rfl⟩
    all_goals size_bound
  | iL A B =>
    left; right; right; right; left
    unfold iLCase
    reduce_case
    refine ⟨A, form_le ?_, B, form_le ?_, rfl⟩
    all_goals size_bound
  | iR A B =>
    left; right; right; right; right; left
    unfold iRCase
    reduce_case
    refine ⟨A, form_le ?_, B, form_le ?_, rfl⟩
    all_goals size_bound
  | iI A B =>
    left; right; right; right; right; right
    unfold iICase
    reduce_case
    refine ⟨A, form_le ?_, B, form_le ?_, rfl⟩
    all_goals size_bound
  | dist x A B =>
    right; left; left
    unfold distCase
    reduce_case
    refine ⟨x, name_le ?_, A, form_le ?_, B, form_le ?_, rfl⟩
    all_goals size_bound
  | t x A =>
    right; left; right; left
    unfold tCase
    reduce_case
    refine ⟨x, name_le ?_, A, form_le ?_, rfl⟩
    all_goals size_bound
  | four x A =>
    right; left; right; right; left
    unfold fourCase
    reduce_case
    refine ⟨x, name_le ?_, A, form_le ?_, rfl⟩
    all_goals size_bound
  | comm x y A =>
    right; left; right; right; right; left
    unfold commCase
    reduce_case
    refine ⟨x, name_le ?_, y, name_le ?_, A, form_le ?_, rfl⟩
    all_goals size_bound
  | five x A =>
    right; left; right; right; right; right
    unfold fiveCase
    reduce_case
    refine ⟨x, name_le ?_, A, form_le ?_, rfl⟩
    all_goals size_bound
  | eqRefl x =>
    right; right; left; left
    unfold eqReflCase
    reduce_case
    refine ⟨x, name_le ?_, rfl⟩
    all_goals size_bound
  | eqSymm x y =>
    right; right; left; right; left
    unfold eqSymmCase
    reduce_case
    refine ⟨x, name_le ?_, y, name_le ?_, rfl⟩
    all_goals size_bound
  | eqTrans x y z =>
    right; right; left; right; right; left
    unfold eqTransCase
    reduce_case
    refine ⟨x, name_le ?_, y, name_le ?_, z, name_le ?_, rfl⟩
    all_goals size_bound
  | den x y h =>
    right; right; left; right; right; right; left
    unfold denCase
    reduce_case
    refine ⟨x, name_le ?_, y, name_le ?_, h, rfl⟩
    all_goals size_bound
  | ax12 x y A =>
    right; right; left; right; right; right; right; left
    unfold ax12Case
    reduce_case
    refine ⟨x, name_le ?_, y, name_le ?_, A, form_le ?_, rfl⟩
    all_goals size_bound
  | bd x y A h =>
    right; right; left; right; right; right; right; right; left
    unfold bdCase
    reduce_case
    refine ⟨x, name_le ?_, y, name_le ?_, A, form_le ?_, h, rfl⟩
    all_goals size_bound
  | ind A hb hf =>
    rw [Form.embed_empty]
    right; right; left; right; right; right; right; right; right
    unfold indCase
    reduce_case
    refine ⟨A, form_le ?_, hb, hf, rfl⟩
    all_goals size_bound
  | congr c x y =>
    cases c with
    | zero =>
      right; right; right; left; left
      unfold congr_zeroCase
      reduce_case
      refine ⟨x, name_le ?_, y, name_le ?_, rfl⟩
      all_goals size_bound
    | succL z =>
      right; right; right; left; right; left
      unfold congr_succLCase
      reduce_case
      refine ⟨z, name_le ?_, x, name_le ?_, y, name_le ?_, rfl⟩
      all_goals size_bound
    | succR z =>
      right; right; right; left; right; right; left
      unfold congr_succRCase
      reduce_case
      refine ⟨z, name_le ?_, x, name_le ?_, y, name_le ?_, rfl⟩
      all_goals size_bound
    | leL z =>
      right; right; right; left; right; right; right; left
      unfold congr_leLCase
      reduce_case
      refine ⟨z, name_le ?_, x, name_le ?_, y, name_le ?_, rfl⟩
      all_goals size_bound
    | leR z =>
      right; right; right; left; right; right; right; right; left
      unfold congr_leRCase
      reduce_case
      refine ⟨z, name_le ?_, x, name_le ?_, y, name_le ?_, rfl⟩
      all_goals size_bound
    | addL z t =>
      right; right; right; left; right; right; right; right; right; left
      unfold congr_addLCase
      reduce_case
      refine ⟨z, name_le ?_, t, name_le ?_, x, name_le ?_, y, name_le ?_, rfl⟩
      all_goals size_bound
    | addM z t =>
      right; right; right; left; right; right; right; right; right; right; left
      unfold congr_addMCase
      reduce_case
      refine ⟨z, name_le ?_, t, name_le ?_, x, name_le ?_, y, name_le ?_, rfl⟩
      all_goals size_bound
    | addR z t =>
      right; right; right; left; right; right; right; right; right; right; right; left
      unfold congr_addRCase
      reduce_case
      refine ⟨z, name_le ?_, t, name_le ?_, x, name_le ?_, y, name_le ?_, rfl⟩
      all_goals size_bound
    | mulL z t =>
      right; right; right; left; right; right; right; right; right; right; right; right; left
      unfold congr_mulLCase
      reduce_case
      refine ⟨z, name_le ?_, t, name_le ?_, x, name_le ?_, y, name_le ?_, rfl⟩
      all_goals size_bound
    | mulM z t =>
      right; right; right; left; right; right; right; right; right; right; right; right; right; left
      unfold congr_mulMCase
      reduce_case
      refine ⟨z, name_le ?_, t, name_le ?_, x, name_le ?_, y, name_le ?_, rfl⟩
      all_goals size_bound
    | mulR z t =>
      right; right; right; left; right; right; right; right; right; right; right; right; right; right
      unfold congr_mulRCase
      reduce_case
      refine ⟨z, name_le ?_, t, name_le ?_, x, name_le ?_, y, name_le ?_, rfl⟩
      all_goals size_bound
  | atomVac a x h =>
    cases a with
    | eq y z =>
      right; right; right; right; left; left
      unfold vac_eqCase
      reduce_case
      refine ⟨y, name_le ?_, z, name_le ?_, x, name_le ?_, by simpa [Atom.vars] using h, rfl⟩
      all_goals size_bound
    | zero y =>
      right; right; right; right; left; right; left
      unfold vac_zeroCase
      reduce_case
      refine ⟨y, name_le ?_, x, name_le ?_, by simpa [Atom.vars] using h, rfl⟩
      all_goals size_bound
    | succ y z =>
      right; right; right; right; left; right; right; left
      unfold vac_succCase
      reduce_case
      refine ⟨y, name_le ?_, z, name_le ?_, x, name_le ?_, by simpa [Atom.vars] using h, rfl⟩
      all_goals size_bound
    | add y z t =>
      right; right; right; right; left; right; right; right; left
      unfold vac_addCase
      reduce_case
      refine ⟨y, name_le ?_, z, name_le ?_, t, name_le ?_, x, name_le ?_, by simpa [Atom.vars] using h, rfl⟩
      all_goals size_bound
    | mul y z t =>
      right; right; right; right; left; right; right; right; right; left
      unfold vac_mulCase
      reduce_case
      refine ⟨y, name_le ?_, z, name_le ?_, t, name_le ?_, x, name_le ?_, by simpa [Atom.vars] using h, rfl⟩
      all_goals size_bound
    | le y z =>
      right; right; right; right; left; right; right; right; right; right
      unfold vac_leCase
      reduce_case
      refine ⟨y, name_le ?_, z, name_le ?_, x, name_le ?_, by simpa [Atom.vars] using h, rfl⟩
      all_goals size_bound
  | holeCong i => cases i
  | holeVac i => cases i
  | basic a ha =>
    right; right; right; right; right
    rw [Form.embed_empty]
    exact List.any_eq_true.mpr ⟨a, ha, by simp⟩

set_option maxHeartbeats 1200000 in
theorem of_unroll (n : Nat) (h : unroll n) : AxCode n := by
  unfold unroll propositional quantifier other congruence vacuity at h
  rcases h with h | h | h | h | h | h
  · rcases h with h | h | h | h | h | h
    · unfold kCase at h
      revert h
      reduce_case
      rintro ⟨A, _, B, _, he⟩
      exact ⟨_, he, .k A B⟩
    · unfold sCase at h
      revert h
      reduce_case
      rintro ⟨A, _, B, _, C, _, he⟩
      exact ⟨_, he, .s A B C⟩
    · unfold clCase at h
      revert h
      reduce_case
      rintro ⟨A, _, B, _, he⟩
      exact ⟨_, he, .cl A B⟩
    · unfold iLCase at h
      revert h
      reduce_case
      rintro ⟨A, _, B, _, he⟩
      exact ⟨_, he, .iL A B⟩
    · unfold iRCase at h
      revert h
      reduce_case
      rintro ⟨A, _, B, _, he⟩
      exact ⟨_, he, .iR A B⟩
    · unfold iICase at h
      revert h
      reduce_case
      rintro ⟨A, _, B, _, he⟩
      exact ⟨_, he, .iI A B⟩
  · rcases h with h | h | h | h | h
    · unfold distCase at h
      revert h
      reduce_case
      rintro ⟨x, _, A, _, B, _, he⟩
      exact ⟨_, he, .dist x A B⟩
    · unfold tCase at h
      revert h
      reduce_case
      rintro ⟨x, _, A, _, he⟩
      exact ⟨_, he, .t x A⟩
    · unfold fourCase at h
      revert h
      reduce_case
      rintro ⟨x, _, A, _, he⟩
      exact ⟨_, he, .four x A⟩
    · unfold commCase at h
      revert h
      reduce_case
      rintro ⟨x, _, y, _, A, _, he⟩
      exact ⟨_, he, .comm x y A⟩
    · unfold fiveCase at h
      revert h
      reduce_case
      rintro ⟨x, _, A, _, he⟩
      exact ⟨_, he, .five x A⟩
  · rcases h with h | h | h | h | h | h | h
    · unfold eqReflCase at h
      revert h
      reduce_case
      rintro ⟨x, _, he⟩
      exact ⟨_, he, .eqRefl x⟩
    · unfold eqSymmCase at h
      revert h
      reduce_case
      rintro ⟨x, _, y, _, he⟩
      exact ⟨_, he, .eqSymm x y⟩
    · unfold eqTransCase at h
      revert h
      reduce_case
      rintro ⟨x, _, y, _, z, _, he⟩
      exact ⟨_, he, .eqTrans x y z⟩
    · unfold denCase at h
      revert h
      reduce_case
      rintro ⟨x, _, y, _, hs, he⟩
      exact ⟨_, he, .den x y hs⟩
    · unfold ax12Case at h
      revert h
      reduce_case
      rintro ⟨x, _, y, _, A, _, he⟩
      exact ⟨_, he, .ax12 x y A⟩
    · unfold bdCase at h
      revert h
      reduce_case
      rintro ⟨x, _, y, _, A, _, hs, he⟩
      exact ⟨_, he, .bd x y A hs⟩
    · unfold indCase at h
      revert h
      reduce_case
      rintro ⟨A, _, hb, hf, he⟩
      exact ⟨_, he, by simpa using (Ax.ind (P := Empty) (b := Arithmetic.base) A hb hf)⟩
  · rcases h with h | h | h | h | h | h | h | h | h | h | h
    · unfold congr_zeroCase at h
      revert h
      reduce_case
      rintro ⟨x, _, y, _, he⟩
      exact ⟨_, he, .congr (.zero) x y⟩
    · unfold congr_succLCase at h
      revert h
      reduce_case
      rintro ⟨z, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.succL z) x y⟩
    · unfold congr_succRCase at h
      revert h
      reduce_case
      rintro ⟨z, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.succR z) x y⟩
    · unfold congr_leLCase at h
      revert h
      reduce_case
      rintro ⟨z, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.leL z) x y⟩
    · unfold congr_leRCase at h
      revert h
      reduce_case
      rintro ⟨z, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.leR z) x y⟩
    · unfold congr_addLCase at h
      revert h
      reduce_case
      rintro ⟨z, _, t, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.addL z t) x y⟩
    · unfold congr_addMCase at h
      revert h
      reduce_case
      rintro ⟨z, _, t, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.addM z t) x y⟩
    · unfold congr_addRCase at h
      revert h
      reduce_case
      rintro ⟨z, _, t, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.addR z t) x y⟩
    · unfold congr_mulLCase at h
      revert h
      reduce_case
      rintro ⟨z, _, t, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.mulL z t) x y⟩
    · unfold congr_mulMCase at h
      revert h
      reduce_case
      rintro ⟨z, _, t, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.mulM z t) x y⟩
    · unfold congr_mulRCase at h
      revert h
      reduce_case
      rintro ⟨z, _, t, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.mulR z t) x y⟩
  · rcases h with h | h | h | h | h | h
    · unfold vac_eqCase at h
      revert h
      reduce_case
      rintro ⟨y, _, z, _, x, _, hs, he⟩
      exact ⟨_, he, .atomVac (.eq y z) x (by simpa [Atom.vars] using hs)⟩
    · unfold vac_zeroCase at h
      revert h
      reduce_case
      rintro ⟨y, _, x, _, hs, he⟩
      exact ⟨_, he, .atomVac (.zero y) x (by simpa [Atom.vars] using hs)⟩
    · unfold vac_succCase at h
      revert h
      reduce_case
      rintro ⟨y, _, z, _, x, _, hs, he⟩
      exact ⟨_, he, .atomVac (.succ y z) x (by simpa [Atom.vars] using hs)⟩
    · unfold vac_addCase at h
      revert h
      reduce_case
      rintro ⟨y, _, z, _, t, _, x, _, hs, he⟩
      exact ⟨_, he, .atomVac (.add y z t) x (by simpa [Atom.vars] using hs)⟩
    · unfold vac_mulCase at h
      revert h
      reduce_case
      rintro ⟨y, _, z, _, t, _, x, _, hs, he⟩
      exact ⟨_, he, .atomVac (.mul y z t) x (by simpa [Atom.vars] using hs)⟩
    · unfold vac_leCase at h
      revert h
      reduce_case
      rintro ⟨y, _, z, _, x, _, hs, he⟩
      exact ⟨_, he, .atomVac (.le y z) x (by simpa [Atom.vars] using hs)⟩
  · obtain ⟨a,ha,he⟩ := List.any_eq_true.mp h
    exact ⟨a, eq_of_beq he, by simpa using (Ax.basic (P := Empty) a ha)⟩

theorem unroll_iff (n : Nat) : AxCode n ↔ unroll n :=
  ⟨to_unroll n, of_unroll n⟩

end SIT.Schema

