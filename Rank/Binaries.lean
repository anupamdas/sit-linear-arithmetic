import Rank.LetterRange

/-!
# Literal singleton notation for binary integers
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {P Q : Type} {f : P → T m} {A B : Form P}


open Form Sharp.Recast
def dbl : Bool → Fm
  | false => .atom (.add 1 1 0)
  | true => ex 2 (conj (.atom (.add 1 1 2)) (.atom (.succ 2 0)))

def attach (b : Bool) (i : P) : Form P := ex 1 (conj (dbl b).embed (hole i 1))
def front (b : Bool) : List Tok :=
  [.neg,.all] ++ varWord 1 ++ [.neg,.neg,.imp] ++ word (dbl b) ++
    [.neg,.all] ++ varWord 0 ++ [.imp] ++ word (Form.eq 0 1)
def start (m : Engine) [Engine.Wide m] : T m := Warp.std m (.atom (.zero 0))
def push (b : Bool) (w : T m) := (W0 m).R.word (front b) ⋄ w

theorem attach_eq (f : P → T m) (i : P) (b : Bool) :
    write f (attach b i) = push b (f i) := by
  have le : ∀ ts us : List Tok, (W0 m).R.word (ts ++ us) =
      (W0 m).R.word ts ⋄ (W0 m).R.word us :=
    Sharp.MatrixScan.append_eq (W0 m)
  have c := Sharp.MatrixScan.cons_eq (W0 m)
  unfold attach ex conj write
  simp only [subst,subst_embed]
  change ng (al (letter m 1) (ng (ng (im (ink f (dbl b).embed) (ng
    (al (letter m 0) (im (Warp.std m (Form.eq 0 1)) (f i)))))))) = _
  rw [ink_std,push,front]
  simp only [le, c .neg [.all], c .neg [.neg,.imp], c .neg [.imp], Sharp.assoc]

def width : ℕ := (front true).length + (front false).length + 2

def digit (x : m.X) : Bool := decide (x ≠ 2*m.R.half x)

omit [Engine.Wide m] in
theorem digit_split (x : m.X) :
    x = if digit x then 2*m.R.half x+1 else 2*m.R.half x := by
  unfold digit
  split
  · next u =>
    have h := of_decide_eq_true u
    obtain ⟨b,g⟩ := hfloor x
    have t := b.lt_of_ne (Ne.symm h)
    counting
  · next u => exact not_not.mp (of_decide_eq_false (Bool.eq_false_iff.mpr u))

omit [Engine.Wide m] in
theorem shorter (h : x ≠ 0) : m.R.half x < x :=
  lreflect (by have : m.R.len x = m.R.len (m.R.half x)+1 := Blocks.Weak.half_len m.basic h; counting)

def result (f : m.X → T m) (i : m.X) :=
  if i=0 then start m else push (digit i) (f (m.R.half i))

def maximum (i : m.X) := (width:m.X)*(m.R.len i+1)

theorem push_size (b : Bool) (w : T m) :
    size (push b w) = (front b).length + size w := by rw [push,cat,sw]

theorem result_bound {f : m.X → T m} (a : ∀ j, j < i → size (f j) ≤ maximum j) :
    size (result f i) ≤ maximum i := by
  rw [result]
  split
  · next e =>
    rw [e,maximum,lzero,zero_add,mul_one,start,Warp.std,wordOf,sw]
    exact Nat.cast_le.mpr (by decide)
  · next e =>
    have h := a _ (shorter e)
    unfold maximum at *
    rw [push_size,show m.R.len i = m.R.len (m.R.half i)+1 from Blocks.Weak.half_len m.basic e,
      mul_add,mul_one,add_comm _ (width:m.X)]
    exact add_le_add (Nat.cast_le.mpr (by cases digit i <;> unfold width <;> omega)) h


end
end Rank.Gap

