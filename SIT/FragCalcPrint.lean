import SIT.FragCalcTemplate
import SIT.FragModal

/-!
# Literal template printing with weak induction

These calculations work in any model of a positive fragment, including on
nonstandard words. Induction here is exclusively on standard templates and
standard exponents. All existence facts for concatenation come from FragWord.
-/
namespace SIT.FragModal
open Semantics RingOps Words

variable {D : Type} {M : Str D} {R : RingOps M}

theorem power_mono {u v : D} (h : M.le u v) (n : Nat) :
    M.le (power R u n) (power R v n) := by
  induction n with
  | zero => exact R.refl _
  | succ n ih => exact R.mul_le_mul ih h

theorem power_add (R : RingOps M) (v : D) (n k : Nat) :
    power R v (n+k) = R.mulFn (power R v n) (power R v k) := by
  induction k with
  | zero => rw [Nat.add_zero,power,R.mul_one]
  | succ k ih => rw [Nat.add_succ,power,ih,R.mul_assoc];rfl

theorem power_emb (R : RingOps M) (n k : Nat) : power R (R.emb n) k = R.emb (n^k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [power,ih,R.mul_emb,Nat.pow_succ]

theorem power_pos (x : R.Word) (n : Nat) : R.LT (R.emb 0) (power R x.scale n) := by
  induction n with
  | zero => exact R.one_pos
  | succ n ih => exact R.mul_pos ih ((R.pos_iff _).mpr x.scale_ne)

namespace Model
variable {T : Theory} {m : Model T} {P : Type} {f : P → m.R.Word} {u : m.D} (h : T.HasWords)

local infixr:70 " ⋄ " => FragWord.Word.cat (m.laws h)

def print (f : P → m.R.Word) : Form P → m.R.Word
  | .hole i _ => f i
  | .atom a => m.R.word (atomWord a)
  | .neg a => m.R.word [.neg] ⋄ print f a
  | .imp a b => m.R.word [.imp] ⋄ print f a ⋄ print f b
  | .iff a b => m.R.word [.iff] ⋄ print f a ⋄ print f b
  | .all i a => m.R.word [.all] ⋄ m.R.word (varWord i) ⋄ print f a
  | .bd i j a => m.R.word [.bd] ⋄ m.R.word (varWord i) ⋄ m.R.word (varWord j) ⋄ print f a

theorem literal_cons (d : Tok) (ts : List Tok) :
    m.R.word (d :: ts) = m.R.word [d] ⋄ m.R.word ts := FragWord.word_append m.R (m.laws h) [d] ts

theorem literal_append (ts us : List Tok) :
    m.R.word (ts ++ us) = m.R.word ts ⋄ m.R.word us := FragWord.word_append m.R (m.laws h) _ _

theorem print_embed (f : P → m.R.Word) (A : Fm) :
    print h f A.embed = m.R.word (word A) := by
  unfold Form.embed
  induction A with
  | hole i => cases i
  | atom => rfl
  | _ => simp only [Form.subst,print,Words.word,List.append_assoc,literal_append h, *] <;>
    (symm; rw [literal_cons h]; try simp only [literal_append h])

theorem print_subst {Q : Type} (f : Q → m.R.Word) (g : P → Nat → Form Q) (A : Form P) :
    print h f (A.subst g) = print h (fun p : P × Nat => print h f (g p.1 p.2))
      (A.subst fun i x => .hole (i,x) x) := by
  induction A <;> simp_all [Form.subst,print]

theorem lit_bound (hu : m.M.le (m.R.emb 16) u) (w : List Tok) :
    m.M.le (m.R.word w).scale (power m.R u w.length) := by
  have h := power_mono (R := m.R) hu w.length
  rw [power_emb] at h
  exact h

theorem tag_bound (hu : m.M.le (m.R.emb 16) u) (d : Tok) :
    m.M.le (m.R.word [d]).scale (power m.R u 1) := lit_bound hu [d]

theorem name_bound (hu : m.M.le (m.R.emb 16) u) (x : Nat) :
    m.M.le (m.R.word (varWord x)).scale (power m.R u (varLen x)) := by
  simpa only [varWord_length] using lit_bound hu (varWord x)

theorem print_bound (hu : m.M.le (m.R.emb 16) u) (hf : ∀ i, m.M.le (f i).scale u)
    (A : Form P) : m.M.le (print h f A).scale (power m.R u A.len) := by
  induction A with
  | hole i x =>
    have hp : m.M.le (m.R.emb 1) (power m.R u (varLen x)) :=
      m.R.trans ((m.R.one_le_iff _).mpr ((m.R.pos_iff _).mp
        (power_pos (m.R.word [.v]) (varLen x)))) (power_mono (R := m.R) hu _)
    rw [Form.len,power_add,power,power,m.R.one_mul]
    exact m.R.trans (hf i) (m.R.le_mul_of_pos_right _ ((m.R.pos_iff _).mpr
      ((m.R.one_le_iff _).mp hp)))
  | atom a =>
    simpa only [atomWord_length] using lit_bound hu (atomWord a)
  | neg a h =>
    rw [Form.len,power_add]; exact m.R.mul_le_mul (tag_bound hu _) h
  | imp a b h k =>
    rw [Form.len,Nat.add_assoc,power_add,power_add]
    exact m.R.mul_le_mul (tag_bound hu _) (m.R.mul_le_mul h k)
  | iff a b h k =>
    rw [Form.len,Nat.add_assoc,power_add,power_add]
    exact m.R.mul_le_mul (tag_bound hu _) (m.R.mul_le_mul h k)
  | all i a h =>
    rw [Form.len,Nat.add_assoc,power_add,power_add]
    exact m.R.mul_le_mul (tag_bound hu _) (m.R.mul_le_mul (name_bound hu _) h)
  | bd i j a h =>
    simp only [Form.len,Nat.add_assoc,power_add]
    exact m.R.mul_le_mul (tag_bound hu _) (m.R.mul_le_mul (name_bound hu _)
      (m.R.mul_le_mul (name_bound hu _) h))

end Model
end SIT.FragModal
