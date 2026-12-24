import Bridge.ReplayRanges
import Bridge.BinaryBlocks
import Bridge.TermEq
import Bridge.DataForm

/-! # Token budgets for fixed literal blocks on nonstandard operands -/
namespace SIT.Sharp.Recast.Padded
open Sharp.Padded
variable [View]
open FragModal Semantics
noncomputable section
variable {m : World} {p r a x y w : m.R.Word} {W : List Nat} {d k : Nat}

omit [View] in
/-- The standard exponent is exactly the number of literal copies. -/
private theorem repeat_word (x : m.R.Word) (k : Nat) :
    ∃ v : m.R.Word, v.scale = power m.R x.scale k ∧
      m.h.size v = m.O.mul (m.R.emb k) (m.h.size x) := by
  induction k with
  | zero =>
    refine ⟨m.stream.empty,rfl,?_⟩
    rw [size_empty,m.h.emb_zero,m.h.discrete.mul_comm,m.h.discrete.mul_zero]
  | succ k ih =>
    obtain ⟨y,e,f⟩ := ih
    refine ⟨y ⋄ x,?_,?_⟩
    · rw [scaleJoin,e,power]
    rw [size_cat,m.h.add_eq,f,← m.R.add_emb,m.h.add_eq,m.h.emb_one]
    exact (succ_mul m.h ..).symm

omit [View] in
theorem power_size (h : m.M.le w.scale (power m.R x.scale k)) :
    m.O.le (m.h.size w) (m.O.mul (m.R.emb k) (m.h.size x)) := by
  obtain ⟨v,e,f⟩ := repeat_word x k
  rw [← f,size_le,e]
  exact h

theorem block_size {P : Type} {f : P → m.R.Word} (u : m.R.Word)
    (h : ∀ i, m.M.le (f i).scale u.scale) (ds : List (Form P)) :
    m.O.le (m.h.size (Syntax.block f ds))
      (m.O.mul (m.R.emb (Model.cost ds)) (m.O.succ (m.h.size u))) := by
  let t := u ⋄ m.R.word [.sep]
  have e : m.h.size t = m.O.succ (m.h.size u) := by
    unfold t
    rw [size_cat,size_token,m.h.add_eq,m.h.emb_one]
    rfl
  rw [← e]
  exact power_size (Syntax.block_bound (u := t.scale)
    (FragWord.Word.right_le_cat_scale m.ind _ (m.R.word [.sep]))
    (fun i => m.R.trans (h i) (FragWord.Word.left_le_cat_scale m.ind _ _)) ds)

theorem charge (u : Build.Data p d W) (h : m.stream.member p a) (k : Nat)
    (cost : m.O.le (m.h.size w) (m.O.mul (m.R.emb k) (m.O.succ (m.h.size (u.term a))))) :
    m.O.le (m.h.size w) (width (k*(Build.rate W + 1)) a) := by
  unfold width
  rw [← m.R.mul_emb,m.h.mul_eq,m.h.discrete.mul_assoc]
  apply m.h.discrete.trans cost
  apply mul_l m.h
  rw [← m.R.add_emb,m.h.add_eq,m.h.emb_one]
  change m.O.le _ (m.O.mul (m.O.succ _) _)
  rw [succ_mul m.h]
  have t := m.h.discrete.trans (u.linear (u.line_get h))
    (mul_l m.h _ (le_add m.h _ m.O.one))
  have pos : m.O.le m.O.one (m.O.succ (m.h.size a)) :=
    m.h.discrete.one_le (m.h.discrete.succ_ne_zero _)
  exact m.h.discrete.trans (add_r m.h t _) (add_l m.h _ pos)

theorem args_fit {t : Words.Tok} (W : List Nat) (i : Bool) :
    m.M.le (Names.args x y i).scale
      (Binary.combine W t (Names.wrappedWord W x) (Names.wrappedWord W y)).scale := by
  unfold Binary.combine
  apply m.R.trans _ (FragWord.Word.right_le_cat_scale m.ind _ _)
  apply m.R.trans _ (FragWord.Word.right_le_cat_scale m.ind _ _)
  cases i
  · exact m.R.trans (FragWord.Word.right_le_cat_scale m.ind _ x)
      (FragWord.Word.left_le_cat_scale m.ind _ _)
  apply m.R.trans _ (FragWord.Word.right_le_cat_scale m.ind _ _)
  apply m.R.trans _ (FragWord.Word.right_le_cat_scale m.ind _ _)
  exact FragWord.Word.right_le_cat_scale m.ind _ y

def mpCost (W : List Nat) :=
  ((Replay.liftPattern Ordinary.checker).len + 1) * (Build.rate W + 1)

theorem mp_size (u : Build.Data p d W) (h : m.stream.member p a) :
    m.O.le (m.h.size (u.lifted a ⋄ m.stream.sep)) (width (mpCost W) a) := by
  apply charge u h
  let x := u.term a ⋄ m.R.word [.sep]
  have e : m.h.size x = m.O.succ (m.h.size (u.term a)) := by
    unfold x
    rw [size_cat,size_token,m.h.add_eq,m.h.emb_one]
    rfl
  rw [← e]
  apply power_size
  have sep : m.M.le (m.R.emb 16) x.scale :=
    FragWord.Word.right_le_cat_scale m.ind _ (m.R.word [.sep])
  rw [power,scaleJoin]
  exact m.R.mul_le_mul (Model.print_bound hasWords (m := m.target)
    (f := fun _ : Unit => u.term a) sep (fun _ => FragWord.Word.left_le_cat_scale m.ind _ _)
    (Replay.liftPattern Ordinary.checker)) sep

end
end SIT.Sharp.Recast.Padded
