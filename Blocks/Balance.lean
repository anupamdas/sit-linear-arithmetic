import Blocks.Banks
import Blocks.Blocks

/-!
# Prefix-list grammar and argument balance

An expression with k pending roots has total length k plus its slot
sum. Every proper prefix still has positive demand. This condition
determines the extent of an expression uniquely.
-/

namespace Blocks.Rank
open SIT SIT.Form SIT.Words

def toDigit (d : Tok) : Digit :=
  ⟨digit d,Nat.lt_trans (digit_lt d) (by decide)⟩
def digits (w : List Tok) := w.map toDigit

def view : List Fm → List Digit
  | [] => [nilD]
  | a::p => consD :: (digits (word a) ++ view p)

def scan (p : List Fm) := (view p).reverse

structure Front (xs : List Digit) (k : Nat) : Prop where
  endEq : slots xs + k = xs.length
  prev : ∀ u v, xs = u ++ v → v ≠ [] → u.length < slots u + k

variable {p q u v : List Digit} {m n i j : Nat} {d : Digit}

theorem digit_injective (d e : Tok) (h : toDigit d = toDigit e) : d = e :=
  digit_inj (congrArg Fin.val h)

theorem digits_inj {p q : List Tok} (h : digits p = digits q) : p = q :=
  (List.map_inj_right digit_injective).mp h

theorem dig_cons (d : Tok) (p : List Tok) :
    digits (d::p) = toDigit d :: digits p := rfl

theorem dig_append (p q : List Tok) : digits (p ++ q) = digits p ++ digits q :=
  List.map_append

theorem dig_len (a : Fm) : (digits (word a)).length = a.len := by
  rw [digits,List.length_map,word_length]

theorem Front.empty : Front [] 0 := by
  refine ⟨rfl,?_⟩
  intro u v e ne
  exact False.elim (ne (List.append_eq_nil_iff.mp e.symm).2)

theorem Front.append (h : Front p m) (g : Front q n) : Front (p ++ q) (m+n) := by
  constructor
  · rw [slots_append,List.length_append,← h.endEq,← g.endEq]
    omega
  intro u v e ne
  rcases List.append_eq_append_iff.mp e with ⟨a,rfl,eq⟩|⟨a,eq,hq⟩
  · rw [slots_append,List.length_append,← h.endEq]
    have := g.prev a v eq ne
    omega
  · by_cases ha : a = []
    · subst a
      rw [List.append_nil] at eq
      subst p
      have pos := g.prev [] q rfl (by simpa [hq] using ne)
      rw [List.length_nil,slots] at pos
      have := h.endEq
      omega
    · have := h.prev u a eq ha
      omega

theorem Front.node (d : Digit) (h : Front p (arity d)) : Front (d::p) 1 := by
  constructor
  · rw [slots,List.length_cons,← h.endEq]
    omega
  intro u v e ne
  cases u with
  | nil => simp [slots]
  | cons a u =>
    rw [List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,e⟩ := e
    have := h.prev u v e ne
    rw [slots,List.length_cons]
    omega

theorem Front.unambiguous (hp : Front p n) (hq : Front q n) (e : p ++ u = q ++ v) :
    p = q ∧ u = v := by
  suffices p = q by
    subst q
    exact ⟨rfl,List.append_cancel_left e⟩
  rcases List.append_eq_append_iff.mp e with ⟨a,he,_⟩|⟨a,he,_⟩
  · by_cases ha : a = []
    · simpa [ha] using he.symm
    · have := hq.prev _ _ he ha
      have := hp.endEq
      omega
  · by_cases ha : a = []
    · simpa [ha] using he
    · have := hp.prev _ _ he ha
      have := hq.endEq
      omega

theorem var_front (x : Nat) : Front (digits (varWord x)) 1 := by
  induction x with
  | zero => exact Front.node (toDigit .v) Front.empty
  | succ x ih => exact Front.node (toDigit .tick) ih

theorem atom_front (a : Atom) : Front (digits (atomWord a)) 1 := by
  cases a with
  | zero => exact Front.node (toDigit .zero) (var_front _)
  | eq | succ | le =>
    rw [atomWord,dig_cons,dig_append]
    exact Front.node _ ((var_front _).append (var_front _))
  | add | mul =>
    rw [atomWord,dig_cons,dig_append,dig_append]
    exact Front.node _ (((var_front _).append (var_front _)).append (var_front _))

theorem form_front (a : Fm) : Front (digits (word a)) 1 := by
  induction a with
  | hole i => cases i
  | atom a => exact atom_front a
  | imp a b ha hb | iff a b ha hb =>
    rw [word,dig_cons,dig_append]
    exact Front.node _ (ha.append hb)
  | neg a h => exact Front.node (toDigit .neg) h
  | all i a h =>
    rw [word,dig_cons,dig_append]
    exact Front.node _ ((var_front i).append h)
  | bd i j a h =>
    rw [word,dig_cons,dig_append,dig_append]
    exact Front.node _ (((var_front i).append (var_front j)).append h)

theorem view_front (p : List Fm) : Front (view p) 1 := by
  induction p with
  | nil => exact Front.node nilD Front.empty
  | cons a p ih => exact Front.node consD ((form_front a).append ih)

theorem view_length (p : List Fm) :
    (view p).length = (proofWord p).length+1 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [view,List.length_cons,List.length_append,dig_len,ih,proofWord,
      List.length_append,word_length,List.length_cons]

theorem scan_length (p : List Fm) :
    (scan p).length = (proofWord p).length+1 := by
  rw [scan,List.length_reverse,view_length]

/-- Use only the two reversed-scan cut queries, even for data spanning
several pages. -/
theorem difference {a b c : List Digit} {t : Tables}
    (ht : Correct (a ++ b ++ c).reverse t) :
    t.query (a ++ b ++ c).reverse (c.length+b.length) =
      t.query (a ++ b ++ c).reverse c.length + slots b := by
  have rev_slots (w : List Digit) : slots w.reverse = slots w := by
    induction w with
    | nil => rfl
    | cons d w ih => rw [List.reverse_cons,slots_append,ih,slots,slots,slots]; omega
  have len : c.length+b.length ≤ (a ++ b ++ c).reverse.length := by simp
  rw [ht.lookup len,ht.lookup (by omega : c.length ≤ (a ++ b ++ c).reverse.length),
    List.reverse_append,List.reverse_append,sum_add]
  simp only [List.drop_left' (by simp : c.reverse.length = c.length),
     sumTo,List.take_append_of_le_length (by simp : b.length ≤ b.reverse.length),
     ← List.length_reverse (as := b),List.take_length,List.take_left,rev_slots]

end Blocks.Rank

