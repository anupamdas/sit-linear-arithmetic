import Rank.Divergence
import Blocks.Trailing

/-!
# Recovering a literal standard conclusion

The width, the position of the last cut and even the last formula length
are ambient numbers. A match through the second separator makes the
last formula standard. Only then do we use ordinary list induction.
-/

namespace Rank
open Blocks.Rank Blocks.Plain SIT SIT.Words
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {T : Trail A} {n r z : K}

theorem Binary.small_integer (A : Binary K) {k : ℕ} (h : A.Z r) (l : 0 ≤ r)
    (u : r ≤ (k:K)) : ∃ i : ℕ, i ≤ k ∧ r = i := by
  induction k with
  | zero =>
    rw [Nat.cast_zero] at u
    exact ⟨0,le_rfl,by rw [Nat.cast_zero]; linarith⟩
  | succ k ih =>
    rcases u.eq_or_lt with e|e
    · exact ⟨k+1,le_rfl,e⟩
    have g := A.step h (A.cast _) e
    rw [Nat.cast_succ] at g
    obtain ⟨i,hi,f⟩ := ih (by linarith)
    exact ⟨i,by omega,f⟩

def Binary.token (A : Binary K) (z i : K) :=
  A.part z (4*i) - 16*A.part z (4*(i+1))

theorem Binary.codes (A : Binary K) (l : List Tok) (j z : K)
    (last : A.part z (4*(j+l.length)) = 1)
    (seen : ∀ i : ℕ, ∀ h : i < l.length, A.token z (j+i) = (digit l[i]:K)) :
    A.part z (4*j) = ((pack l):K) := by
  induction l generalizing j with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,add_zero] at last
    rwa [pack,Nat.cast_one]
  | cons t p ih =>
    have f := seen 0 (by simp)
    rw [Nat.cast_zero,add_zero,Binary.token,List.getElem_cons_zero] at f
    have g := ih (j+1) (by rw [List.length_cons,Nat.cast_succ] at last
                           rwa [show j+1+(p.length:K)=j+(p.length+1:K) by ring])
      (by intro i hi
          have e := seen (i+1) (Nat.succ_lt_succ hi)
          rwa [List.getElem_cons_succ,Nat.cast_succ,show j+((i:K)+1)=j+1+(i:K) by ring] at e)
    rw [pack,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith

/-- The piece has r occupied positions followed by ticks. A separator
inside it after the final formula is required only if there is room.
The formula z itself may be longer than the entire piece. -/
structure Last (T : Trail A) (z n r : K) : Prop where
  zn : A.Z n
  nn : 0 ≤ n
  zz : A.Z z
  leading : T.d 0 = sep
  pad : ∀ i, A.Z i → r ≤ i → i < T.h → T.d i = tick
  clean : ∀ i, A.Z i → 0 < i → i ≤ n → i < r → T.d i ≠ sep
  endSep : n+1 < r → T.d (n+1) = sep
  sentinel : A.part z (4*n) = 1
  matchAt : ∀ i, A.Z i → 0 ≤ i → i < n → i+1 < r →
    A.token z (n-1-i) = ((T.d (i+1)).val:K)

namespace Trail
variable (T)

theorem seed_digit {d i : ℕ} (h : i < d) :
    (T.seed d)[i]? = some (T.d (i:K)) := by
  rw [seed,List.getElem?_map,List.getElem?_range h]
  rfl

theorem seed_zero {d : ℕ} (h : 0 < d) : (T.seed d)[0]? = some (T.d 0) := by
  rw [seed_digit T h,Nat.cast_zero]

variable {T} {d : ℕ} {a : Fm} {i : ℕ}

theorem sep_at (p : List.IsPrefix (tag a) (T.seed d)) :
    T.d (((word a).length:K)+1) = sep := by
  obtain ⟨v,e⟩ := p
  have len : (word a).length+1 < d := by
    have h := congrArg List.length e
    rw [T.seed_length,List.length_append,tag_length,←word_length] at h
    omega
  have f := T.seed_digit len
  rw [← e,Nat.cast_succ,List.getElem?_append_left
    (by rw [tag_length,←word_length]; omega)] at f
  exact Option.some.inj (by
    rw [← f,tag,List.cons_append,List.getElem?_cons_succ]
    have hl : (word a).length = (digits (word a)).reverse.length := by
      rw [List.length_reverse,digits,List.length_map]
    rw [hl,List.getElem?_concat_length])

theorem tag_at (p : List.IsPrefix (tag a) (T.seed d)) (hi : i < (word a).length) :
    T.d ((i:K)+1) = toDigit (word a)[(word a).length-1-i] := by
  obtain ⟨v,e⟩ := p
  have len : i+1 < d := by
    have h := congrArg List.length e
    rw [T.seed_length,List.length_append,tag_length,←word_length] at h
    omega
  have f := T.seed_digit len
  rw [← e,Nat.cast_succ,List.getElem?_append_left (by rw [tag_length,←word_length]; omega),
    tag,List.cons_append,List.getElem?_cons_succ,List.getElem?_append_left
      (by rw [List.length_reverse,digits,List.length_map]; exact hi),List.getElem?_eq_getElem (by rw [List.length_reverse,digits,List.length_map]; exact hi),
    List.getElem_reverse] at f
  unfold digits at f
  simp only [List.length_map,List.getElem_map] at f
  exact Option.some.inj f.symm

end Trail

variable {d : ℕ} {a : Fm}

theorem Last.covers (s : Last T z n r) (p : List.IsPrefix (tag a) (T.seed d)) :
    ((word a).length:K) + 1 < r := by
  apply lt_of_not_ge
  intro h
  have u := T.deep ((word a).length+1)
  rw [Nat.cast_succ] at u
  exact (by decide : sep ≠ tick) ((Trail.sep_at p).symm.trans
    (s.pad _ (A.add (A.cast _) A.one) h u))

theorem Last.size (s : Last T z n r) (p : List.IsPrefix (tag a) (T.seed d)) :
    n = ((word a).length:K) := by
  have h := s.covers p
  have l : n < ((word a).length:K)+1 := by
    apply lt_of_not_ge
    intro bad
    exact s.clean _ (A.add (A.cast _) A.one) (by positivity) bad h (Trail.sep_at p)
  have e := A.step s.zn (A.add (A.cast _) A.one) l
  obtain ⟨i,c,u⟩ := A.small_integer (k := (word a).length) s.zn s.nn (by linarith)
  rcases c.eq_or_lt with eq|lt
  · rwa [←eq]
  have bad := s.endSep (by linarith)
  rw [u,Trail.tag_at p lt] at bad
  exact (no_sep a ((digit_injective _ Tok.sep bad) ▸ List.getElem_mem ..)).elim

theorem Last.literal (s : Last T z n r) (p : List.IsPrefix (tag a) (T.seed d)) :
    z = ((SIT.Words.code a):K) := by
  have h := s.covers p
  have l := s.size p
  have g : A.part z (4*(0+((word a).length:K))) = 1 := by
    rw [zero_add,← l,s.sentinel]
  suffices ∀ j : ℕ, ∀ u : j < (word a).length,
      A.token z (0+j) = (digit (word a)[j]:K) by
    have e := A.codes (word a) 0 z g this
    rwa [mul_zero,Binary.part,A.pzero,div_one,A.floor_fix s.zz] at e
  intro j u
  let i := (word a).length-1-j
  have il : i < (word a).length := by unfold i; omega
  have de : (word a).length-1-i = j := by unfold i; omega
  have f : i+1+j = (word a).length := by unfold i; omega
  have w := congrArg (Nat.cast : ℕ → K) f
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at w
  have a1 : (i:K) < ((word a).length:K) := (Nat.cast_lt).mpr il
  have q := s.matchAt i (A.cast i) (Nat.cast_nonneg _) (by linarith) (by linarith)
  rw [show n-1-(i:K) = 0+j by linarith,Trail.tag_at p il] at q
  simp only [de,toDigit] at q
  exact q

end Rank
