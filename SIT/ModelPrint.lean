import SIT.Stable
import SIT.TypedIntro
import SIT.ArityScan
import SIT.SchemaIntro

/-!
# Printing fixed patterns in arbitrary models

The pattern is standard. For each occurrence of a hole the printer
copies its entire argument word, whose scale need not be standard.
-/
namespace SIT.Stable
open Scan Words Semantics.RingOps
open Scan.Grammar (counts)
open Param (Model)
variable {m : Model} {P : Type} {f : P → m.R.Word} {u : m.D}

def print (f : P → m.R.Word) : Form P → m.R.Word
  | .hole i _ => f i
  | .atom a => m.R.word (atomWord a)
  | .neg a => m.R.word [.neg] ⋄ print f a
  | .imp a b => m.R.word [.imp] ⋄ print f a ⋄ print f b
  | .iff a b => m.R.word [.iff] ⋄ print f a ⋄ print f b
  | .all i a => m.R.word [.all] ⋄ m.R.word (varWord i) ⋄ print f a
  | .bd i j a => m.R.word [.bd] ⋄ m.R.word (varWord i) ⋄ m.R.word (varWord j) ⋄ print f a

theorem form (hf : ∀ i, counts.form m (f i)) (A : Form P) : counts.form m (print f A) := by
  induction A with
  | hole i => exact hf i
  | atom a => exact counts.form_atom a
  | neg _ ih => exact counts.form_neg ih
  | imp _ _ ih ij => exact counts.form_imp ih ij
  | iff _ _ ih ij => exact counts.form_iff_tag ih ij
  | all x _ ih => exact counts.form_all (Word.var_name m.ind m.R x) ih
  | bd x y _ ih => exact counts.form_bd (Word.var_name m.ind m.R x) (Word.var_name m.ind m.R y) ih

theorem print_clean (hf : ∀ i, counts.form m (f i)) (A : Form P) :
    (m.R.stream m.ind).clean (print f A) := (form hf A).1.1.clean

theorem literal_cons (m : Model) (d : Tok) (ts : List Tok) :
    m.R.word (d :: ts) = m.R.word [d] ⋄ m.R.word ts := m.R.word_append m.ind [d] ts

theorem literal_append (m : Model) (ts us : List Tok) :
    m.R.word (ts ++ us) = m.R.word ts ⋄ m.R.word us := m.R.word_append m.ind _ _

theorem print_embed (f : P → m.R.Word) (A : Fm) :
    print f A.embed = m.R.word (word A) := by
  unfold Form.embed
  induction A with
  | hole i => cases i
  | atom => rfl
  | _ => simp only [Form.subst,print,Words.word,List.append_assoc,literal_append, *] <;>
    (symm; rw [literal_cons]; try simp only [literal_append])

theorem print_subst {Q : Type} (f : Q → m.R.Word) (g : P → Nat → Form Q) (A : Form P) :
    print f (A.subst g) = print (fun p : P × Nat => print f (g p.1 p.2))
      (A.subst fun i x => .hole (i,x) x) := by
  induction A <;> simp_all [Form.subst,print]

theorem lit_bound (hu : m.M.le (m.R.emb 16) u) (w : List Tok) :
    m.M.le (m.R.word w).scale (power m u w.length) := by
  have h := power_mono hu w.length
  rw [power_emb] at h
  exact h

theorem tag_bound (hu : m.M.le (m.R.emb 16) u) (d : Tok) :
    m.M.le (m.R.word [d]).scale (power m u 1) := lit_bound hu [d]

theorem name_bound (hu : m.M.le (m.R.emb 16) u) (x : Nat) :
    m.M.le (m.R.word (varWord x)).scale (power m u (varLen x)) := by
  simpa only [varWord_length] using lit_bound hu (varWord x)

theorem print_bound (hu : m.M.le (m.R.emb 16) u) (hf : ∀ i, m.M.le (f i).scale u)
    (A : Form P) : m.M.le (print f A).scale (power m u A.len) := by
  induction A with
  | hole i x =>
    have hp : m.M.le (m.R.emb 1) (power m u (varLen x)) :=
      m.R.trans ((m.R.one_le_iff _).mpr ((m.R.pos_iff _).mp
        (power_pos (m.R.word [.v]) (varLen x)))) (power_mono hu _)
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

end SIT.Stable
