import SIT.SharpSlice
import SIT.SharpLetters

/-!
# Token membership is a literal substring test

A successful list test at an in-range index produces exactly the
corresponding ordinary one-token slice.
-/
namespace SIT.Sharp
open Words
variable {m : World} {x u : m.R.Word} {i : m.D} {t : Tok}

theorem token_slice :
    Slice x i (m.R.word [t]) ↔ m.R.LT i (m.h.size x) ∧ Digit m x.raw i (m.R.emb (digit t)) := by
  have read (v : m.R.Word) (e : Slice x i v) (h : m.h.size v = m.R.emb 1) :
      Digit m x.raw i (m.R.emb (digit t)) ↔ Digit m v.raw m.O.zero (m.R.emb (digit t)) := by
    have b := e.digits (i := m.R.emb 0) (d := m.R.emb (digit t)) (by rw [h]; exact m.R.one_pos)
    rw [m.R.add_zero,m.h.emb_zero] at b
    exact b
  constructor
  · intro s
    have b := s.bound
    rw [size_token] at b
    exact ⟨(m.R.lt_iff ..).mpr b,(read _ s (size_token m t)).mpr (token_digit m t)⟩
  · rintro ⟨lt,g⟩
    obtain ⟨v,s,h⟩ := slice_exists ((m.R.lt_iff ..).mp lt)
    have eq : v = m.R.word [t] := by
      apply digit_ext (h.trans (size_token m t).symm)
      intro j hj d hd
      have z : j = m.O.zero := by
        rw [h,← m.R.zero_add (m.R.emb 1),m.R.lt_succ_iff] at hj
        exact ((m.R.le_zero_iff _).mp hj).trans m.h.emb_zero
      subst j
      rw [hd.unique ((read _ s h).mp g)]
      exact token_digit _ _
    exact eq ▸ s

theorem letters_slice (ts : List Tok) (hi : m.R.LT i (m.h.size x)) :
    Letters ts m x.raw i ↔ ∃ t, t ∈ ts ∧ Slice x i (m.R.word [t]) :=
  ⟨fun ⟨t,ht,b⟩ => ⟨t,ht,token_slice.mpr ⟨hi,b⟩⟩,
    fun ⟨t,ht,s⟩ => ⟨t,ht,(token_slice.mp s).2⟩⟩

theorem digit_standard (m : World) (x i : m.D) :
    ∃ n : Nat, n < 16 ∧ Digit m x i (m.R.emb n) ∧
      ∀ k : Nat, Digit m x i (m.R.emb k) → k = n := by
  obtain ⟨d,h,lt⟩ := digit_exists m x i
  obtain ⟨n,_,rfl⟩ := m.R.small _ _ (m.R.le_of_lt lt)
  exact ⟨n,(m.R.lt_emb ..).mp lt,h,fun _ e => m.R.inj (e.unique h)⟩

end SIT.Sharp
