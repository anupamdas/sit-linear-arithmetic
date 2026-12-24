import Rank.Alphabetic

/-!
# Four-bit tests on actual words, with the sentinel left in place
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X}


theorem digit_iff (h : m.Upper) (x i d : m.X) :
    m.lang.nibble x i d ↔ Sharp.Digit (W h) x i d := by
  rw [nibble,Sharp.Digit,offset,add] 
  rw [mul,emb,emb,Nat.cast_ofNat,Nat.cast_ofNat,
    show 4*(i+1) = 4*i+4 by ring,msp_add x (4*i) 4 (by exact nat_small m 4)]
  rw [mul_comm _ 16,add_comm _ d,eq_comm]

theorem digit_code (l : i < size w) :
    m.lang.nibble w.code i d ↔ Sharp.Digit (W h) w.raw i d := by
  rw [digit_iff h,Sharp.digit_bits,Sharp.digit_bits]
  refine and_congr_right (fun _ => forall_congr' fun j => forall_congr' fun g => ?_)
  have a : j < (4:m.X) := by
    change j < (W h).R.emb 4 at g
    rwa [emb,Nat.cast_ofNat] at g
  obtain ⟨v,e,r⟩ := word_edge w
  rw [add,offset]
  exact iff_congr (low e (show 4*i+j < 4*size w by counting)
    (show w.code = 1*(v+1)+w.raw by rw [word_code,r,one_mul])) Iff.rfl

theorem token (p i : m.X) (d : Tok) : m.lang.token p i d ↔
    m.lang.nibble p i ((digit d : ℕ) : m.X) := by
  rw [Language.token,num]

theorem token_code (l : i < size w) (d : Tok) :
    m.lang.token w.code i d ↔ Sharp.Slice w i (tag h d) := by
  rw [token,digit_code l,Sharp.token_slice,emb]
  exact (and_iff_right l).symm

theorem nibble_exists (w : Text h) (i : m.X) :
    ∃ d, m.lang.nibble w.code i d := by
  obtain ⟨d,g,_⟩ := Sharp.digit_exists (W h) w.code i
  exact ⟨d,(digit_iff h ..).mpr g⟩

theorem same_iff {a b u v : m.X} (h : m.lang.nibble a i u) (k : m.lang.nibble b j v) :
    m.lang.sameDigit a i b j ↔ u=v := by
  rw [nibble] at h k
  read_terms [Language.sameDigit]
  constructor <;> intro g <;> counting

theorem unique_token {x : m.X} {t u : Tok} (h : m.Upper)
    (a : m.lang.token x i t) (b : m.lang.token x i u) : t = u := by
  rw [token,← emb h] at a b
  exact digit_inj ((W h).R.inj (nibble_unique a b))

theorem token_exists (h : m.Upper) (x i : m.X) :
    (∃ d, d ≤ 13 ∧ m.lang.nibble x i d) ↔ ∃ t : Tok, m.lang.token x i t := by
  constructor
  · rintro ⟨d,b,p⟩
    have dl : (W h).M.le d ((W h).R.emb 13) := by rw [emb,Nat.cast_ofNat]; exact b
    obtain ⟨n,l,rfl⟩ := (W h).R.small _ _ dl
    have u : ∃ t : Tok, digit t=n := by
      have q : ∀ k : Fin 14, ∃ t ∈ [Tok.tick,.v,.eq,.zero,.succ,.add,.mul,.le,.imp,
          .neg,.iff,.all,.bd,.sep], digit t = k.val := by decide
      obtain ⟨s,_,p⟩ := q ⟨n,Nat.lt_succ_of_le l⟩
      exact ⟨s,p⟩
    obtain ⟨t,rfl⟩ := u
    exact ⟨t,by rw [token,← emb h]; exact p⟩
  · rintro ⟨t,q⟩
    rw [token] at q
    exact ⟨_,by
      have l : digit t ≤ 13 := by cases t <;> decide
      have b := ((W h).R.le _ _).mpr l
      rw [emb,emb,Nat.cast_ofNat] at b
      exact b, q⟩


end
end Rank.Print

