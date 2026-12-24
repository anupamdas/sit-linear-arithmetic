import SIT.FragCheck
import SIT.Schema

/-!
# Unrolling the fragment's axiom scheme on natural codes

The logical patterns and their numerical constructors are shared with
`SIT.Schema`. Only the two tests for induction and the finite base vary.
All quantified word arguments are bounded by the tested code.
-/
namespace SIT.FragCheck.Num
open Words Combine StringArithmetic Grammar Schema

def MatrixCode (I : Fm → Bool) (n : Nat) : Prop :=
  ∃ A : Fm, code A = n ∧ I A = true ∧ A.WF ∧ 1 ∉ A.vars

def AxCode (I : Fm → Bool) (b : List Fm) (n : Nat) : Prop :=
  ∃ A : Fm, code A = n ∧ FragCalc.Ax I b Empty A

def someMatrix (I : Fm → Bool) (n : Nat) (P : Nat → Prop) : Prop :=
  ∃ v ≤ n, MatrixCode I v ∧ P v

def indCase (I : Fm → Bool) (n : Nat) : Prop :=
  someMatrix I n fun A => indC A = n

def baseCase (b : List Fm) (n : Nat) : Prop :=
  ∃ A ∈ b, code A = n

def other (I : Fm → Bool) (n : Nat) : Prop :=
  eqReflCase n ∨ eqSymmCase n ∨ eqTransCase n ∨ denCase n ∨ ax12Case n ∨
  bdCase n ∨ indCase I n

def unroll (I : Fm → Bool) (b : List Fm) (n : Nat) : Prop :=
  propositional n ∨ quantifier n ∨ other I n ∨ congruence n ∨ vacuity n ∨ baseCase b n

variable {I : Fm → Bool} {b : List Fm}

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
    someMatrix I n P ↔ ∃ a : Fm, code a ≤ n ∧ I a = true ∧ a.WF ∧ 1 ∉ a.vars ∧ P (code a) := by
  constructor
  · rintro ⟨v,hv,⟨a,rfl,hb,hw,hf⟩,hp⟩
    exact ⟨a,hv,hb,hw,hf,hp⟩
  · rintro ⟨a,ha,hb,hw,hf,hp⟩
    exact ⟨_,ha,⟨a,rfl,hb,hw,hf⟩,hp⟩

private theorem shorter {u v : List Tok} (h : u.length < v.length) : pack u ≤ pack v := by
  apply Nat.le_trans (Nat.le_of_lt (pack_bounds u).2)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 4 * u.length + 1 ≤ 4 * v.length))
    (pack_bounds v).1

private theorem form_le {a b : Fm} (h : a.len < b.len) : code a ≤ code b :=
  shorter (by simpa using h : (word a).length < (word b).length)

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

private def beginsAll : Fm → Bool
  | .all .. => true
  | _ => false

private theorem logical_not_basic {a : Fm} (ha : logical a = true) :
    ¬ Schema.baseCase (code a) := by
  intro h
  obtain ⟨B,hB,he⟩ := List.any_eq_true.mp h
  obtain rfl := code_inj (eq_of_beq he)
  have all : Arithmetic.base.all beginsAll = true := by decide
  have head := List.all_eq_true.mp all _ hB
  cases B <;> contradiction

private theorem logical_not_ind {a : Fm} (ha : logical a = true) :
    ¬ Schema.indCase (code a) := by
  rintro ⟨_,_,⟨A,rfl,_,_⟩,he⟩
  rw [indC_code] at he
  obtain rfl := code_inj he
  simp [logical] at ha

theorem to_unroll (n : Nat) (h : AxCode I b n) : unroll I b n := by
  obtain ⟨A,rfl,ha⟩ := h
  rcases cases_ax ha with h | h | ⟨a,hb,hw,hf,rfl⟩
  · have old : Schema.AxCode (code A) :=
      ⟨A,rfl,FragCalc.ax_bounded.mp (logical_sound h)⟩
    rcases Schema.to_unroll _ old with hp | hq | ho | hc | hv | hb
    · exact .inl hp
    · exact .inr (.inl hq)
    · refine .inr (.inr (.inl ?_))
      unfold Schema.other at ho
      unfold other
      have hn := logical_not_ind h
      simp only [hn, or_false] at ho
      exact ho.imp_right fun h₁ => h₁.imp_right fun h₂ => h₂.imp_right fun h₃ =>
        h₃.imp_right fun h₄ => h₄.imp_right Or.inl
    · exact .inr (.inr (.inr (.inl hc)))
    · exact .inr (.inr (.inr (.inr (.inl hv))))
    · exact False.elim (logical_not_basic h hb)
  · exact .inr (.inr (.inr (.inr (.inr ⟨A,h,rfl⟩))))
  · right; right; left; right; right; right; right; right; right
    unfold indCase
    rw [bind_matrix]
    refine ⟨a,form_le ?_,hb,hw,hf,indC_code a⟩
    simp only [Form.len, Form.eq, Form.ex, Form.inductionAx, Form.conj,
      Atom.len, Atom.vars, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, varLen]
    omega

local macro "reduce_case" : tactic =>
  `(tactic| simp only [bind_name, bind_form, bind_matrix, Ne, vCode_eq, eqC_code,
    zeroC_code, succC_code, leC_code, addC_code, mulC_code, negC_code, impC_code,
    allC_code, iffC_code, exC_code, bdC_code, indC_code])

set_option maxHeartbeats 1200000 in
theorem of_unroll (n : Nat) (h : unroll I b n) : AxCode I b n := by
  unfold unroll propositional quantifier other congruence vacuity at h
  rcases h with h | h | h | h | h | h
  · rcases h with h | h | h | h | h | h
    · unfold kCase at h; revert h; reduce_case
      rintro ⟨A, _, B, _, he⟩
      exact ⟨_, he, .k A B⟩
    · unfold sCase at h; revert h; reduce_case
      rintro ⟨A, _, B, _, C, _, he⟩
      exact ⟨_, he, .s A B C⟩
    · unfold clCase at h; revert h; reduce_case
      rintro ⟨A, _, B, _, he⟩
      exact ⟨_, he, .cl A B⟩
    · unfold iLCase at h; revert h; reduce_case
      rintro ⟨A, _, B, _, he⟩
      exact ⟨_, he, .iL A B⟩
    · unfold iRCase at h; revert h; reduce_case
      rintro ⟨A, _, B, _, he⟩
      exact ⟨_, he, .iR A B⟩
    · unfold iICase at h; revert h; reduce_case
      rintro ⟨A, _, B, _, he⟩
      exact ⟨_, he, .iI A B⟩
  · rcases h with h | h | h | h | h
    · unfold distCase at h; revert h; reduce_case
      rintro ⟨x, _, A, _, B, _, he⟩
      exact ⟨_, he, .dist x A B⟩
    · unfold tCase at h; revert h; reduce_case
      rintro ⟨x, _, A, _, he⟩
      exact ⟨_, he, .t x A⟩
    · unfold fourCase at h; revert h; reduce_case
      rintro ⟨x, _, A, _, he⟩
      exact ⟨_, he, .four x A⟩
    · unfold commCase at h; revert h; reduce_case
      rintro ⟨x, _, y, _, A, _, he⟩
      exact ⟨_, he, .comm x y A⟩
    · unfold fiveCase at h; revert h; reduce_case
      rintro ⟨x, _, A, _, he⟩
      exact ⟨_, he, .five x A⟩
  · rcases h with h | h | h | h | h | h | h
    · unfold eqReflCase at h; revert h; reduce_case
      rintro ⟨x, _, he⟩
      exact ⟨_, he, .eqRefl x⟩
    · unfold eqSymmCase at h; revert h; reduce_case
      rintro ⟨x, _, y, _, he⟩
      exact ⟨_, he, .eqSymm x y⟩
    · unfold eqTransCase at h; revert h; reduce_case
      rintro ⟨x, _, y, _, z, _, he⟩
      exact ⟨_, he, .eqTrans x y z⟩
    · unfold denCase at h; revert h; reduce_case
      rintro ⟨x, _, y, _, hs, he⟩
      exact ⟨_, he, .den x y hs⟩
    · unfold ax12Case at h; revert h; reduce_case
      rintro ⟨x, _, y, _, A, _, he⟩
      exact ⟨_, he, .ax12 x y A⟩
    · unfold bdCase at h; revert h; reduce_case
      rintro ⟨x, _, y, _, A, _, hs, he⟩
      exact ⟨_, he, .bd x y A hs⟩
    · unfold indCase at h; revert h; reduce_case
      rintro ⟨A, _, hb, hw, hf, he⟩
      exact ⟨_, he, by simpa using (FragCalc.Ax.ind (admitInd := I) (P := Empty) (b := b) A hb hw hf)⟩
  · rcases h with h | h | h | h | h | h | h | h | h | h | h
    · unfold congr_zeroCase at h; revert h; reduce_case
      rintro ⟨x, _, y, _, he⟩
      exact ⟨_, he, .congr (.zero) x y⟩
    · unfold congr_succLCase at h; revert h; reduce_case
      rintro ⟨z, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.succL z) x y⟩
    · unfold congr_succRCase at h; revert h; reduce_case
      rintro ⟨z, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.succR z) x y⟩
    · unfold congr_leLCase at h; revert h; reduce_case
      rintro ⟨z, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.leL z) x y⟩
    · unfold congr_leRCase at h; revert h; reduce_case
      rintro ⟨z, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.leR z) x y⟩
    · unfold congr_addLCase at h; revert h; reduce_case
      rintro ⟨z, _, t, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.addL z t) x y⟩
    · unfold congr_addMCase at h; revert h; reduce_case
      rintro ⟨z, _, t, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.addM z t) x y⟩
    · unfold congr_addRCase at h; revert h; reduce_case
      rintro ⟨z, _, t, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.addR z t) x y⟩
    · unfold congr_mulLCase at h; revert h; reduce_case
      rintro ⟨z, _, t, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.mulL z t) x y⟩
    · unfold congr_mulMCase at h; revert h; reduce_case
      rintro ⟨z, _, t, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.mulM z t) x y⟩
    · unfold congr_mulRCase at h; revert h; reduce_case
      rintro ⟨z, _, t, _, x, _, y, _, he⟩
      exact ⟨_, he, .congr (.mulR z t) x y⟩
  · rcases h with h | h | h | h | h | h
    · unfold vac_eqCase at h; revert h; reduce_case
      rintro ⟨y, _, z, _, x, _, hs, he⟩
      exact ⟨_, he, .atomVac (.eq y z) x (by simpa [Atom.vars] using hs)⟩
    · unfold vac_zeroCase at h; revert h; reduce_case
      rintro ⟨y, _, x, _, hs, he⟩
      exact ⟨_, he, .atomVac (.zero y) x (by simpa [Atom.vars] using hs)⟩
    · unfold vac_succCase at h; revert h; reduce_case
      rintro ⟨y, _, z, _, x, _, hs, he⟩
      exact ⟨_, he, .atomVac (.succ y z) x (by simpa [Atom.vars] using hs)⟩
    · unfold vac_addCase at h; revert h; reduce_case
      rintro ⟨y, _, z, _, t, _, x, _, hs, he⟩
      exact ⟨_, he, .atomVac (.add y z t) x (by simpa [Atom.vars] using hs)⟩
    · unfold vac_mulCase at h; revert h; reduce_case
      rintro ⟨y, _, z, _, t, _, x, _, hs, he⟩
      exact ⟨_, he, .atomVac (.mul y z t) x (by simpa [Atom.vars] using hs)⟩
    · unfold vac_leCase at h; revert h; reduce_case
      rintro ⟨y, _, z, _, x, _, hs, he⟩
      exact ⟨_, he, .atomVac (.le y z) x (by simpa [Atom.vars] using hs)⟩
  · obtain ⟨a,ha,he⟩ := h
    exact ⟨a, he, by simpa using (FragCalc.Ax.basic (admitInd := I) (P := Empty) a ha)⟩

theorem unroll_iff (n : Nat) : AxCode I b n ↔ unroll I b n :=
  ⟨to_unroll n, of_unroll n⟩

end SIT.FragCheck.Num

