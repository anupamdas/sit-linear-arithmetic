import SIT.Anchors
import SIT.Param

/-!
# Finite patterns over internal words

A pattern is a fixed finite expression with places for arbitrary word parameters.
The recursion below is exclusively over the fixed pattern. Parameters and
the matched word are elements of an arbitrary arithmetic model.
-/

namespace SIT.ModelSchema
open Param Semantics Words

structure Syntax (m : Model) where
  form : m.R.Word → Prop
  name : m.R.Word → Prop
  matrix : m.R.Word → Prop

variable {m : Model}

structure Anchors (g : Syntax m) : Prop where
  form : ∀ {w : m.R.Word} {n : Nat}, w.code = m.R.emb n → (g.form w ↔ Grammar.FormCode n)
  name : ∀ {w : m.R.Word} {n : Nat}, w.code = m.R.emb n → (g.name w ↔ StringArithmetic.IsVar n)
  matrix : ∀ {w : m.R.Word} {n : Nat}, w.code = m.R.emb n → (g.matrix w ↔ Grammar.MatrixCode n)

inductive Kind
  | name | form | matrix

def Kind.test (g : Syntax m) : Kind → m.R.Word → Prop
  | .name => g.name
  | .form => g.form
  | .matrix => g.matrix

def Kind.num : Kind → Nat → Prop
  | .name => StringArithmetic.IsVar
  | .form => Grammar.FormCode
  | .matrix => Grammar.MatrixCode

theorem Kind.standard {g : Syntax m} (h : Anchors g) (k : Kind)
    {w : m.R.Word} {n : Nat} (hw : w.code = m.R.emb n) :
    k.test g w ↔ k.num n := by
  cases k
  · exact h.name hw
  · exact h.form hw
  · exact h.matrix hw

theorem Kind.realize (m : Model) (k : Kind) {n : Nat} (h : k.num n) :
    ∃ w : m.R.Word, w.code = m.R.emb n := by
  cases k with
  | name =>
    obtain ⟨i,rfl⟩ := (StringArithmetic.isVar_iff n).mp h
    exact ⟨_,m.R.word_code (varWord i)⟩
  | form =>
    obtain ⟨A,rfl⟩ := h
    exact ⟨_,m.R.word_code (word A)⟩
  | matrix =>
    obtain ⟨A,rfl,_,_⟩ := h
    exact ⟨_,m.R.word_code (word A)⟩

def extend {X : Type} (ρ : Nat → X) (a : X) : Nat → X
  | 0 => a
  | i+1 => ρ i

inductive Expr
  | arg (i : Nat)
  | lit (ts : List Tok)
  | tag (d : Tok) (a : Expr)
  | cat (a b : Expr)

def Expr.num (σ : Nat → Nat) : Expr → Nat
  | .arg i => σ i
  | .lit ts => pack ts
  | .tag d a => digit d + 16 * a.num σ
  | .cat a b => Combine.concat (a.num σ) (b.num σ)

def Expr.eval (m : Model) (ρ : Nat → m.R.Word) : Expr → m.R.Word
  | .arg i => ρ i
  | .lit ts => m.R.word ts
  | .tag d a => RingOps.Word.cat m.ind (m.R.word [d]) (a.eval m ρ)
  | .cat a b => RingOps.Word.cat m.ind (a.eval m ρ) (b.eval m ρ)

theorem cat_standard {a b : m.R.Word} {u v : Nat}
    (hu : a.code = m.R.emb u) (hv : b.code = m.R.emb v) :
    (RingOps.Word.cat m.ind a b).code = m.R.emb (Combine.concat u v) := by
  have hle := a.scale_le_code
  rw [hu] at hle
  obtain ⟨s,hs,he⟩ := m.R.small _ _ hle
  have hp := a.radix
  rw [he,m.R.radix_standard] at hp
  have lt := a.code_lt_twice
  rw [hu,he,m.R.add_emb,m.R.lt_emb] at lt
  have pu := a.code_pos
  have pv := b.code_pos
  rw [hu,m.R.lt_emb] at pu
  rw [hv,m.R.lt_emb] at pv
  have hs' := (StringArithmetic.shift_iff pu).mpr ⟨hp.1,hs,lt⟩
  have hc := RingOps.Word.cat_code_eq m.ind a b
  rw [hu,hv,he,m.R.mul_emb,m.R.add_emb] at hc
  apply m.R.add_cancel (z := m.R.emb s)
  rw [hc,m.R.add_emb,hs',Combine.concat,Nat.add_assoc,← Nat.mul_succ,
    Nat.succ_eq_add_one,Nat.sub_add_cancel pv]

theorem Expr.standard {ρ : Nat → m.R.Word} {σ : Nat → Nat}
    (h : ∀ i, (ρ i).code = m.R.emb (σ i)) (e : Expr) :
    (e.eval m ρ).code = m.R.emb (e.num σ) := by
  induction e with
  | arg i => exact h i
  | lit ts => exact m.R.word_code ts
  | cat a b ia ib => exact cat_standard (m := m) ia ib
  | tag d a ia =>
    rw [eval,RingOps.Word.cat_code,RingOps.block,m.R.word_scale,m.R.word_raw,
      ia,m.R.mul_emb,m.R.add_emb,num]
    cases d <;> rfl

theorem eq_standard {a b : m.R.Word} {u v : Nat} (ha : a.code = m.R.emb u)
    (hb : b.code = m.R.emb v) : a = b ↔ u = v := by
  constructor
  · rintro rfl
    exact m.R.inj (ha.symm.trans hb)
  · rintro rfl
    exact RingOps.Word.code_inj m.ind (ha.trans hb.symm)

inductive Query
  | bind (k : Kind) (body : Query)
  | either (p q : Query)
  | both (p q : Query)
  | different (i j : Nat)
  | matchWord (e : Expr)
  | basic

def Query.num (n : Nat) (σ : Nat → Nat) : Query → Prop
  | .bind k p => ∃ i ≤ n, k.num i ∧ p.num n (extend σ i)
  | .either p q => p.num n σ ∨ q.num n σ
  | .both p q => p.num n σ ∧ q.num n σ
  | .different i j => σ i ≠ σ j
  | .matchWord e => e.num σ = n
  | .basic => Schema.baseCase n

def Query.eval (g : Syntax m) (w : m.R.Word) (ρ : Nat → m.R.Word) : Query → Prop
  | .bind k p => ∃ a : m.R.Word, m.M.le a.code w.code ∧ k.test g a ∧ p.eval g w (extend ρ a)
  | .either p q => p.eval g w ρ ∨ q.eval g w ρ
  | .both p q => p.eval g w ρ ∧ q.eval g w ρ
  | .different i j => ρ i ≠ ρ j
  | .matchWord e => e.eval m ρ = w
  | .basic => ∃ A ∈ Arithmetic.base, m.R.word (word A) = w

theorem Query.standard {g : Syntax m} (h : Anchors g) {w : m.R.Word} {n : Nat}
    (hw : w.code = m.R.emb n) {ρ : Nat → m.R.Word} {σ : Nat → Nat}
    (hρ : ∀ i, (ρ i).code = m.R.emb (σ i)) (q : Query) :
    q.eval g w ρ ↔ q.num n σ := by
  induction q generalizing ρ σ with
  | bind k p ih =>
    rw [eval,num]
    have he (v : m.R.Word) (a : Nat) (hv : v.code = m.R.emb a) :
        p.eval g w (extend ρ v) ↔ p.num n (extend σ a) := by
      apply ih
      intro i
      cases i with
      | zero => exact hv
      | succ j => exact hρ j
    constructor
    · rintro ⟨v,hv,hk,hp⟩
      rw [hw] at hv
      obtain ⟨a,ha,hs⟩ := m.R.small _ _ hv
      exact ⟨a,ha,(k.standard h hs).mp hk,(he v a hs).mp hp⟩
    · rintro ⟨a,ha,hk,hp⟩
      obtain ⟨v,hv⟩ := k.realize m hk
      refine ⟨v,?_,(k.standard h hv).mpr hk,(he v a hv).mpr hp⟩
      rwa [hv,hw,m.R.le]
  | either p q ip iq => exact or_congr (ip hρ) (iq hρ)
  | both p q ip iq => exact and_congr (ip hρ) (iq hρ)
  | different i j => exact not_congr (eq_standard (m := m) (hρ i) (hρ j))
  | matchWord e => exact eq_standard (m := m) (e.standard (m := m) hρ) hw
  | basic =>
    rw [eval,num,Schema.baseCase,List.any_eq_true]
    exact exists_congr fun A => and_congr_right fun _ =>
      (eq_standard (m := m) (m.R.word_code (word A)) hw).trans beq_iff_eq.symm

end SIT.ModelSchema
