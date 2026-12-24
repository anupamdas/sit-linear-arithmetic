import SIT.SharpDigit
import SIT.SharpCensusBase

/-! # Sharp membership in a fixed list of literal tokens -/
namespace SIT.Sharp
open FragBuss Semantics Words

def Letters (ts : List Tok) : Census.Kind :=
  fun m x i => ∃ t, t ∈ ts ∧ Digit m x i (m.R.emb (digit t))

variable {m : World} {x i : m.D}

theorem letters_cons (t : Tok) (ts : List Tok) :
    Letters (t :: ts) m x i ↔ Digit m x i (m.R.emb (digit t)) ∨ Letters ts m x i := by
  unfold Letters
  simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem letters_test (ts : List Tok) : Census.Test (Letters ts) := by
  induction ts with
  | nil =>
    constructor
    · intro m Γ x i hx _
      exact (hx.eqS hx).neg.congr fun _ => by simp [Letters]
    · intro Γ x i hx _
      exact (hx.eq hx).neg.congr fun _ _ => by simp [Letters]
  | cons t ts ih =>
    constructor
    · intro m Γ x i hx hi
      exact ((digit_sharp (m := m) hx hi (FragDef.Num.emb m.h Γ (digit t))).or
        (ih.sharp hx hi)).congr (fun _ => (letters_cons t ts).symm)
    · intro Γ x i hx hi
      exact ((digit_uniform hx hi (Uniform.Num.emb Γ (digit t))).or
        (ih.uniform hx hi)).congr (fun _ _ => (letters_cons t ts).symm)

theorem letters_left (ts : List Tok) (a b : m.R.Word) (hi : ¬ m.O.le (m.h.size a) i) :
    Letters ts m (a ⋄ b).raw i ↔ Letters ts m a.raw i := by
  unfold Letters
  simp only [digit_left a b hi]

theorem letters_right (ts : List Tok) (a b : m.R.Word) :
    Letters ts m (a ⋄ b).raw (m.O.add (m.h.size a) i) ↔ Letters ts m b.raw i := by
  unfold Letters
  rw [← m.h.add_eq]
  simp only [digit_right]

theorem letters_read (ts : List Tok) (t : Tok) (h : Digit m x i (m.R.emb (digit t))) :
    Letters ts m x i ↔ t ∈ ts := by
  refine ⟨?_,fun e => ⟨t,e,h⟩⟩
  rintro ⟨u,hu,e⟩
  exact digit_inj (m.R.inj (e.unique h)) ▸ hu

theorem token_digit (m : World) (t : Tok) :
    Digit m (m.R.word [t]).raw m.O.zero (m.R.emb (digit t)) := by
  have eq : Header.raw [t] = digit t := by cases t <;> rfl
  rw [m.R.word_raw,eq,← m.h.emb_zero]
  exact digit_zero _ ((m.R.lt_emb ..).mpr (Nat.lt_trans (digit_lt _) (by decide)))

theorem letters_one (ts : List Tok) (m : World) (t : Tok) :
    Letters ts m (m.R.word [t]).raw m.O.zero ↔ t ∈ ts :=
  letters_read ts t (token_digit m t)

theorem letters_ticks (ts : List Tok) (m : World) (i : m.D) :
    Letters ts m (m.R.emb 0) i ↔ .tick ∈ ts :=
  letters_read ts .tick (digit_ticks m i)

end SIT.Sharp
