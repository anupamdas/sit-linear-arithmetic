import SIT.SharpUWord

/-!
# The original finite pattern matcher in zero-level models

Expression and query evaluation here use the same word syntax and
finite trees as FragCheck.Pattern.  The standard-input lemma reuses
its numerical matching theorem and supplies exactly the syntax
hypotheses needed by the modal argument.
-/
namespace SIT.Sharp
noncomputable section
open FragModal Semantics Words
open ModelSchema (Kind Expr Query extend axioms)

def World.target (m : World) : FragModal.Model T0 :=
  ⟨m.D,m.M,m.R,m.basic,m.induction⟩

namespace Matcher
open FragCheck
open FragCheck.Pattern (test test_standard realize runNum axioms_num)

abbrev Syntax (m : World) := Pattern.Syntax m.target
abbrev Correct {m : World} (g : Syntax m) := Pattern.Correct g
abbrev Exam := ∀ m, Syntax m

variable {m : World}

def expr (m : World) (ρ : Nat → m.R.Word) : Expr → m.R.Word
  | .arg i => ρ i
  | .lit ts => m.R.word ts
  | .tag d a => FragWord.Word.cat m.ind (m.R.word [d]) (expr m ρ a)
  | .cat a b => FragWord.Word.cat m.ind (expr m ρ a) (expr m ρ b)

theorem cat_standard {a b : m.R.Word} {u v : Nat}
    (hu : a.code = m.R.emb u) (hv : b.code = m.R.emb v) :
    (FragWord.Word.cat m.ind a b).code = m.R.emb (Combine.concat u v) := by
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
  have hc := FragWord.Word.cat_code_eq m.ind a b
  rw [hu,hv,he,m.R.mul_emb,m.R.add_emb] at hc
  apply m.R.add_cancel (z := m.R.emb s)
  rw [hc,m.R.add_emb,hs',Combine.concat,Nat.add_assoc,← Nat.mul_succ,
    Nat.succ_eq_add_one,Nat.sub_add_cancel pv]

theorem expr_standard {ρ : Nat → m.R.Word} {σ : Nat → Nat}
    (h : ∀ i, (ρ i).code = m.R.emb (σ i)) (e : Expr) :
    (expr m ρ e).code = m.R.emb (e.num σ) := by
  induction e with
  | arg i => exact h i
  | lit ts => exact m.R.word_code ts
  | cat a b ia ib => exact cat_standard (m := m) ia ib
  | tag d a ia =>
    rw [expr,FragWord.Word.cat_code,RingOps.block,m.R.word_scale,m.R.word_raw,
      ia,m.R.mul_emb,m.R.add_emb,Expr.num]
    cases d <;> rfl

theorem eq_standard {a b : m.R.Word} {u v : Nat} (ha : a.code = m.R.emb u)
    (hb : b.code = m.R.emb v) : a = b ↔ u = v := by
  constructor
  · rintro rfl
    exact m.R.inj (ha.symm.trans hb)
  · rintro rfl
    exact FragWord.Word.code_inj m.ind (ha.trans hb.symm)

def run (g : Syntax m) (w : m.R.Word) (ρ : Nat → m.R.Word) : Query → Prop
  | .bind k p => ∃ a : m.R.Word, m.M.le a.code w.code ∧ test g k a ∧ run g w (extend ρ a) p
  | .either p q => run g w ρ p ∨ run g w ρ q
  | .both p q => run g w ρ p ∧ run g w ρ q
  | .different i j => ρ i ≠ ρ j
  | .matchWord e => expr m ρ e = w
  | .basic => ∃ A ∈ T0.axioms, m.R.word (word A) = w

theorem run_standard {g : Syntax m} (h : Correct g) {w : m.R.Word} {n : Nat}
    (hw : w.code = m.R.emb n) {ρ : Nat → m.R.Word} {σ : Nat → Nat}
    (hρ : ∀ i, (ρ i).code = m.R.emb (σ i)) (q : Query) :
    run g w ρ q ↔ runNum T0 n σ q := by
  induction q generalizing ρ σ with
  | bind k p ih =>
    rw [run,runNum]
    have he (v : m.R.Word) (a : Nat) (hv : v.code = m.R.emb a) :
        run g w (extend ρ v) p ↔ runNum T0 n (extend σ a) p := by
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
      obtain ⟨v,hv⟩ := realize m.target k hk
      refine ⟨v,?_,(test_standard h k hv).mpr hk,(he v a hv).mpr hb⟩
      rw [hv,hw]
      exact (m.R.le _ _).mpr ha
  | either p q ip iq => exact or_congr (ip hρ) (iq hρ)
  | both p q ip iq => exact and_congr (ip hρ) (iq hρ)
  | different i j => exact not_congr (eq_standard (m := m) (hρ i) (hρ j))
  | matchWord e => exact eq_standard (m := m) (expr_standard (m := m) hρ e) hw
  | basic =>
    rw [run,runNum,Num.baseCase]
    exact exists_congr fun A => and_congr_right fun _ =>
      eq_standard (m := m) (m.R.word_code (word A)) hw


def labels (G : Exam) : Family := fun m =>
  ⟨(G m).form,fun w => run (G m) w (fun _ => m.R.word []) axioms,
   (G m).name,m.R.word [.imp],m.R.word [.all]⟩

theorem agrees (G : Exam) (h : ∀ m, Correct (G m)) : Agrees (labels G) := by
  intro m
  refine ⟨(h m).form,?_,(h m).name,rfl,rfl⟩
  intro w n hw
  change run (G m) w _ axioms ↔ Num.AxCode T0.allowed T0.axioms n
  rw [Num.unroll_iff,← axioms_num T0 n (fun _ => pack [])]
  exact run_standard (h m) hw (fun _ => m.R.word_code []) axioms

end Matcher
end
end SIT.Sharp
