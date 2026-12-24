import Rank.CounterProof

/-!
# Literal word lengths and the original four-bit sentinel
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} 


abbrev W (h : m.Upper) : Sharp.World := ⟨m.X,m.R,h,Sharp.means_length h⟩
abbrev Text (h : m.Upper) := (W h).R.Word
abbrev size (w : Text h) : m.X := (W h).h.size w
abbrev tag (h : m.Upper) (d : Tok) : Text h := (W h).R.word [d]
abbrev empty (h : m.Upper) : Text h := (W h).stream.empty

theorem add (h : m.Upper) (x y : m.X) : (W h).R.addFn x y = x+y :=
  (W h).h.add_eq ..
theorem mul (h : m.Upper) (x y : m.X) : (W h).R.mulFn x y = x*y :=
  (W h).h.mul_eq ..
theorem emb (h : m.Upper) (n : ℕ) : (W h).R.emb n = (n : m.X) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact (W h).h.emb_zero
  | succ n ih =>
    rw [Nat.cast_succ,← (W h).R.add_emb,add,ih,(W h).h.emb_one]
    rfl

theorem offset (h : m.Upper) (i : m.X) : Sharp.offset (W h) i = 4*i := by
  rw [Sharp.offset,mul,emb,Nat.cast_ofNat,mul_comm]

theorem se (h : m.Upper) : size (empty h) = 0 :=
  (Sharp.size_empty (W h)).trans (W h).h.emb_zero

theorem st (h : m.Upper) (t : Tok) : size (tag h t) = 1 :=
  (Sharp.size_token (W h) t).trans (W h).h.emb_one

theorem sw (h : m.Upper) (l : List Tok) : size ((W h).R.word l) = l.length :=
  (Sharp.size_word (W h) l).trans (emb ..)

theorem cat (x y : Text h) : size (x ⋄ y) = size x + size y :=
  (Sharp.size_cat x y).trans (add ..)

theorem word_len (x : Text h) : m.R.len x.code = 4*size x+1 := by
  have a := (Sharp.size_jump x).code_len x
  rw [add,mul,emb,Nat.cast_ofNat,(W h).h.emb_one,mul_comm] at a
  exact a

theorem width_le (x : Text h) : size x ≤ m.R.len x.code := Sharp.size_bound x

theorem size_small (x : Text h) : Small (size x) :=
  (length_small _).mono (width_le _)

theorem word_edge (x : Text h) : ∃ v, m.lang.boundary (4*size x) v ∧ x.scale = v+1 := by
  obtain ⟨⟨v,d,e⟩,a⟩ := Sharp.size_jump x
  rw [add,(W h).h.emb_one] at d
  rw [add,(W h).h.emb_one,mul,emb,Nat.cast_ofNat,mul_comm] at a
  rw [mul,emb,Nat.cast_ofNat,mul_comm] at e
  exact ⟨v,(edge ..).mpr ⟨e,by rw [← show x.scale = v+1 from d.symm]; exact a⟩,d.symm⟩

theorem word_code (x : Text h) : x.code = x.scale+x.raw := by
  rw [add_comm]; exact add h _ _

theorem word_raw (x : Text h) : m.R.len x.raw ≤ 4*size x := by
  have b := ((Sharp.size_jump x).boundary _).mp x.small
  rw [mul,emb,Nat.cast_ofNat,mul_comm] at b
  exact b

theorem from_code (h : m.Upper) {x n : m.X} (a : m.R.len x = 4*n+1) :
    ∃ p : Text h, p.code = x ∧ size p = n := by
  have b : 4*n ≤ m.R.len x := by rw [a]; exact le_self_add
  obtain ⟨v,e⟩ := edge_exists ((length_small x).mono b)
  obtain ⟨t,l,d⟩ := edge_remainder e x
  have u : m.R.msp x (4*n) = 1 := by
    have z : m.R.len (m.R.msp x (4*n)) = 1 := by counting [lcut x _ b]
    have y := edge_double (edge_zero m)
    rw [zero_add,zero_add,zero_add] at y
    apply (edge_le y z.le).antisymm
    exact pos_iff.mp (lreflect (by rw [z,lzero]; exact zero_lt_one))
  rw [u,one_mul] at d
  rw [← offset h n] at b l
  obtain ⟨p,sp,r⟩ := Sharp.word_exists (m := W h) (x := t) (n := n) (z := x) b l
  obtain ⟨w,g,f⟩ := word_edge p
  rw [show size p = n from sp] at g
  have same := edge_unique e g
  exact ⟨p,by rw [word_code,f,← same,r,d],sp⟩


end
end Rank.Print

