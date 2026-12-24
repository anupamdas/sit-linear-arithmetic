import SIT.FragMatrixScan
import SIT.Grammar

/-! Agreement of the internal matrix scan with ordinary standard syntax. -/
namespace SIT.FragMatrixScan
open Semantics.RingOps Words FragScan
open FragTable (Model)
variable {m : Model}

/-- Combined induction hypothesis on standard fixed strings. -/
structure Reads (m : Model) (ts : List Tok) (b : Bool) (l : List Nat) : Prop where
  ends : Ends (m.R.word ts)
  closed : Closed (m.R.word ts)
  bounded : Bounded (m.R.word ts) ↔ b = true
  absent : Absent (m.R.word ts) ↔ 1 ∉ l

theorem cons_eq (m : Model) (d : Tok) (ts : List Tok) :
    m.R.word (d :: ts) = m.R.word [d] ⋄ m.R.word ts :=
  FragWord.word_append m.R m.ind [d] ts

theorem append_eq (m : Model) (s t : List Tok) :
    m.R.word (s ++ t) = m.R.word s ⋄ m.R.word t :=
  FragWord.word_append m.R m.ind s t

theorem var_eq (m : Model) (i j : Nat) :
    m.R.word (varWord i) = m.R.word (varWord j) ↔ i = j := by
  constructor
  · intro h
    have e := congrArg List.length (m.R.word_inj h)
    simpa [varLen] using e
  · rintro rfl
    rfl

namespace Reads
variable {s t : List Tok} {a b : Bool} {l k : List Nat}

theorem name (m : Model) (x : Nat) : Reads m (varWord x) true [x] := by
  have h := FragWord.Word.var_name m.ind m.R x
  refine ⟨Ends.name h,Closed.name h,⟨fun _ => rfl,fun _ => Bounded.name h⟩,?_⟩
  rw [Absent.name_iff h]
  simp [Ne,var_eq,eq_comm]

theorem cat (hs : Reads m s a l) (ht : Reads m t b k) :
    Reads m (s ++ t) (a && b) (l ++ k) := by
  constructor
  · rw [append_eq]; exact hs.ends.cat ht.ends
  · rw [append_eq]; exact hs.closed.cat ht.closed
  · rw [append_eq,Bounded.cat_iff hs.closed,hs.bounded,ht.bounded,Bool.and_eq_true]
  · rw [append_eq,Absent.cat_iff hs.ends,hs.absent,ht.absent]
    simp

theorem tag {d : Tok} (hs : Reads m s a l)
    (ht : d ≠ .tick) (hb : d ≠ .bd) (ha : d ≠ .all) : Reads m (d :: s) a l := by
  have te := Ends.token (m := m) ht
  have tc := Closed.token (m := m) hb
  constructor
  · rw [cons_eq]; exact te.cat hs.ends
  · rw [cons_eq]; exact tc.cat hs.closed
  · rw [cons_eq,Bounded.cat_iff tc,and_iff_right (Bounded.token ha hb),hs.bounded]
  · rw [cons_eq,Absent.cat_iff te,and_iff_right (Absent.token ht),hs.absent]

theorem all (hs : Reads m s a l) (x : Nat) :
    Reads m (.all :: (varWord x ++ s)) false (x :: l) := by
  have te := Ends.token (m := m) (by decide : Tok.all ≠ .tick)
  have tc := Closed.token (m := m) (by decide : Tok.all ≠ .bd)
  have hv := (name m x).cat hs
  constructor
  · rw [cons_eq]; exact te.cat hv.ends
  · rw [cons_eq]; exact tc.cat hv.closed
  · rw [cons_eq]; simp [Bounded.all]
  · rw [cons_eq,Absent.cat_iff te,and_iff_right (Absent.token (by decide)),hv.absent]
    rfl

theorem bd (hs : Reads m s a l) (x y : Nat) :
    Reads m (.bd :: (varWord x ++ varWord y ++ s)) ((x != y) && a) (x :: y :: l) := by
  have te := Ends.token (m := m) (by decide : Tok.bd ≠ .tick)
  have hu := FragWord.Word.var_name m.ind m.R x
  have hv := FragWord.Word.var_name m.ind m.R y
  have ht := ((name m x).cat (name m y)).cat hs
  constructor
  · rw [cons_eq]; exact te.cat ht.ends
  · rw [cons_eq,append_eq,append_eq,assoc]; exact Closed.bd hu hv hs.closed
  · rw [cons_eq,append_eq,append_eq,assoc,Bounded.bd_iff hu hv,hs.bounded]
    simp [Ne,var_eq]
  · rw [cons_eq,Absent.cat_iff te,and_iff_right (Absent.token (by decide)),ht.absent]
    rfl

theorem atom (m : Model) (r : Atom) : Reads m (atomWord r) true r.vars := by
  cases r with
  | zero x => exact (name m x).tag (by decide) (by decide) (by decide)
  | eq x y | succ x y | le x y =>
    exact ((name m x).cat (name m y)).tag (by decide) (by decide) (by decide)
  | add x y z | mul x y z =>
    exact (((name m x).cat (name m y)).cat (name m z)).tag (by decide) (by decide) (by decide)

theorem formula (m : Model) (A : Fm) : Reads m (word A) A.bounded A.vars := by
  induction A with
  | atom r => exact atom m r
  | hole i => cases i
  | imp A B ih jh | iff A B ih jh => exact (ih.cat jh).tag (by decide) (by decide) (by decide)
  | neg A ih => exact ih.tag (by decide) (by decide) (by decide)
  | all x A ih => exact ih.all x
  | bd x y A ih => exact ih.bd x y

end Reads

end SIT.FragMatrixScan
