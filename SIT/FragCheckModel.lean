import SIT.FragCheckSchema
import SIT.FragModal
import SIT.ModelSchema

/-!
# The ordinary axiom matcher on weak model words

We reuse the original finite syntax trees for the Hilbert schemes from
`ModelSchema`. The formulas in a query range over arbitrary words of the
model, including nonstandard ones. Only the test for matrices and the
finite list of arithmetic axioms depend on the fragment. The argument
using standard inputs is confined to the agreement lemmas.
-/

namespace SIT.FragCheck.Pattern
open Semantics Words FragModal
open ModelSchema (Kind Expr Query extend axioms)

variable {T : Theory}

structure Syntax (m : Model T) where
  form : m.R.Word → Prop
  name : m.R.Word → Prop
  matrix : m.R.Word → Prop

variable {m : Model T}

structure Correct (g : Syntax m) : Prop where
  form : ∀ {w : m.R.Word} {n : Nat}, w.code = m.R.emb n → (g.form w ↔ Grammar.FormCode n)
  name : ∀ {w : m.R.Word} {n : Nat}, w.code = m.R.emb n → (g.name w ↔ StringArithmetic.IsVar n)
  matrix : ∀ {w : m.R.Word} {n : Nat}, w.code = m.R.emb n →
    (g.matrix w ↔ Num.MatrixCode T.allowed n)

def test (g : Syntax m) : Kind → m.R.Word → Prop
  | .name => g.name
  | .form => g.form
  | .matrix => g.matrix

def onNat (T : Theory) : Kind → Nat → Prop
  | .name => StringArithmetic.IsVar
  | .form => Grammar.FormCode
  | .matrix => Num.MatrixCode T.allowed

theorem test_standard {g : Syntax m} (h : Correct g) (k : Kind)
    {w : m.R.Word} {n : Nat} (hw : w.code = m.R.emb n) :
    test g k w ↔ onNat T k n := by
  cases k
  · exact h.name hw
  · exact h.form hw
  · exact h.matrix hw

theorem realize (m : Model T) (k : Kind) {n : Nat} (h : onNat T k n) :
    ∃ w : m.R.Word, w.code = m.R.emb n := by
  cases k with
  | name =>
    obtain ⟨i,rfl⟩ := (StringArithmetic.isVar_iff n).mp h
    exact ⟨_,m.R.word_code (varWord i)⟩
  | form =>
    obtain ⟨A,rfl⟩ := h
    exact ⟨_,m.R.word_code (word A)⟩
  | matrix =>
    obtain ⟨A,rfl,_,_,_⟩ := h
    exact ⟨_,m.R.word_code (word A)⟩

variable (hp : T.HasWords)

def expr (m : Model T) (ρ : Nat → m.R.Word) : Expr → m.R.Word
  | .arg i => ρ i
  | .lit ts => m.R.word ts
  | .tag d a => FragWord.Word.cat (m.laws hp) (m.R.word [d]) (expr m ρ a)
  | .cat a b => FragWord.Word.cat (m.laws hp) (expr m ρ a) (expr m ρ b)

theorem cat_standard {a b : m.R.Word} {u v : Nat}
    (hu : a.code = m.R.emb u) (hv : b.code = m.R.emb v) :
    (FragWord.Word.cat (m.laws hp) a b).code = m.R.emb (Combine.concat u v) := by
  have hle := a.scale_le_code
  rw [hu] at hle
  obtain ⟨s,hs,he⟩ := m.R.small _ _ hle
  have hpow := a.radix
  rw [he,m.R.radix_standard] at hpow
  have lt := a.code_lt_twice
  rw [hu,he,m.R.add_emb,m.R.lt_emb] at lt
  have pu := a.code_pos
  have pv := b.code_pos
  rw [hu,m.R.lt_emb] at pu
  rw [hv,m.R.lt_emb] at pv
  have hs' := (StringArithmetic.shift_iff pu).mpr ⟨hpow.1,hs,lt⟩
  have hc := FragWord.Word.cat_code_eq (m.laws hp) a b
  rw [hu,hv,he,m.R.mul_emb,m.R.add_emb] at hc
  apply m.R.add_cancel (z := m.R.emb s)
  rw [hc,m.R.add_emb,hs',Combine.concat,Nat.add_assoc,← Nat.mul_succ,
    Nat.succ_eq_add_one,Nat.sub_add_cancel pv]

theorem expr_standard {ρ : Nat → m.R.Word} {σ : Nat → Nat}
    (h : ∀ i, (ρ i).code = m.R.emb (σ i)) (e : Expr) :
    (expr hp m ρ e).code = m.R.emb (e.num σ) := by
  induction e with
  | arg i => exact h i
  | lit ts => exact m.R.word_code ts
  | cat a b ia ib => exact cat_standard hp (m := m) ia ib
  | tag d a ia =>
    rw [expr,FragWord.Word.cat_code,RingOps.block,m.R.word_scale,m.R.word_raw,
      ia,m.R.mul_emb,m.R.add_emb,Expr.num]
    cases d <;> rfl

include hp in
theorem eq_standard {a b : m.R.Word} {u v : Nat} (ha : a.code = m.R.emb u)
    (hb : b.code = m.R.emb v) : a = b ↔ u = v := by
  constructor
  · rintro rfl
    exact m.R.inj (ha.symm.trans hb)
  · rintro rfl
    exact FragWord.Word.code_inj (m.laws hp) (ha.trans hb.symm)

def runNum (T : Theory) (n : Nat) (σ : Nat → Nat) : Query → Prop
  | .bind k p => ∃ i ≤ n, onNat T k i ∧ runNum T n (extend σ i) p
  | .either p q => runNum T n σ p ∨ runNum T n σ q
  | .both p q => runNum T n σ p ∧ runNum T n σ q
  | .different i j => σ i ≠ σ j
  | .matchWord e => e.num σ = n
  | .basic => Num.baseCase T.axioms n

def run (g : Syntax m) (w : m.R.Word) (ρ : Nat → m.R.Word) : Query → Prop
  | .bind k p => ∃ a : m.R.Word, m.M.le a.code w.code ∧ test g k a ∧ run g w (extend ρ a) p
  | .either p q => run g w ρ p ∨ run g w ρ q
  | .both p q => run g w ρ p ∧ run g w ρ q
  | .different i j => ρ i ≠ ρ j
  | .matchWord e => expr hp m ρ e = w
  | .basic => ∃ A ∈ T.axioms, m.R.word (word A) = w

theorem run_standard {g : Syntax m} (h : Correct g) {w : m.R.Word} {n : Nat}
    (hw : w.code = m.R.emb n) {ρ : Nat → m.R.Word} {σ : Nat → Nat}
    (hρ : ∀ i, (ρ i).code = m.R.emb (σ i)) (q : Query) :
    run hp g w ρ q ↔ runNum T n σ q := by
  induction q generalizing ρ σ with
  | bind k p ih =>
    rw [run,runNum]
    have he (v : m.R.Word) (a : Nat) (hv : v.code = m.R.emb a) :
        run hp g w (extend ρ v) p ↔ runNum T n (extend σ a) p := by
      apply ih
      intro i
      cases i with
      | zero => exact hv
      | succ j => exact hρ j
    constructor
    · rintro ⟨v,hv,hk,hb⟩
      rw [hw] at hv
      obtain ⟨a,ha,hs⟩ := m.R.small _ _ hv
      exact ⟨a,ha,(test_standard h k hs).mp hk,(he v a hs).mp hb⟩
    · rintro ⟨a,ha,hk,hb⟩
      obtain ⟨v,hv⟩ := realize m k hk
      refine ⟨v,?_,(test_standard h k hv).mpr hk,(he v a hv).mpr hb⟩
      rwa [hv,hw,m.R.le]
  | either p q ip iq => exact or_congr (ip hρ) (iq hρ)
  | both p q ip iq => exact and_congr (ip hρ) (iq hρ)
  | different i j => exact not_congr (eq_standard hp (m := m) (hρ i) (hρ j))
  | matchWord e => exact eq_standard hp (m := m) (expr_standard hp (m := m) hρ e) hw
  | basic =>
    rw [run,runNum,Num.baseCase]
    exact exists_congr fun A => and_congr_right fun _ =>
      eq_standard hp (m := m) (m.R.word_code (word A)) hw

set_option maxHeartbeats 1000000 in
theorem axioms_num (T : Theory) (n : Nat) (σ : Nat → Nat) :
    runNum T n σ axioms = Num.unroll T.allowed T.axioms n := rfl

def Syntax.ax (g : Syntax m) (w : m.R.Word) : Prop :=
  run hp g w (fun _ => m.R.word []) axioms

theorem Correct.ax {g : Syntax m} (h : Correct g) {w : m.R.Word} {n : Nat}
    (hw : w.code = m.R.emb n) :
    g.ax hp w ↔ Num.AxCode T.allowed T.axioms n := by
  rw [Syntax.ax,Num.unroll_iff,← axioms_num T n (fun _ => pack [])]
  exact run_standard hp h hw (fun _ => m.R.word_code []) axioms

def Syntax.labels (g : Syntax m) : Lines.Labels m.R.Word :=
  ⟨g.form,g.ax hp,g.name,m.R.word [.imp],m.R.word [.all]⟩

theorem Correct.labels {g : Syntax m} (h : Correct g) : Anchors m.R T (g.labels hp) :=
  ⟨h.form,h.ax hp,h.name,rfl,rfl⟩

theorem Correct.accept {g : Syntax m} (h : Correct g) (p a : Nat) :
    (∃ x y : m.R.Word, x.code = m.R.emb p ∧ y.code = m.R.emb a ∧
      (m.wordStream hp).accept (g.labels hp) x y) ↔
      checkCode T.allowed T.axioms p a = true := by
  rw [checkCode_iff]
  exact FragModal.accept_iff m.R (m.laws hp) (h.labels hp) p a

theorem agrees (G : (m : Model T) → Syntax m) (ok : ∀ m, Correct (G m)) :
    Agrees (T := T) (fun m => (G m).labels hp) := fun m => (ok m).labels hp

end SIT.FragCheck.Pattern
