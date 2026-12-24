import Rank.Pairing

/-!
# Append-only tables with fixed-width fields
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


def cell (z n i : m.X) := (slice_exists z (i*n) (short n)).choose
def fetch (z n i : m.X) := text (cell z n i)
def prior (z n : m.X) (x : T m) := fetch z n x.code

theorem cell_slice (z n i : m.X) : Slice z (i*n) n (cell z n i) :=
  (slice_exists z (i*n) (short n)).choose_spec

theorem fetch_slice (g : Slice i (j*n) n x.code) : fetch i n j = x := by
  rw [fetch,(cell_slice i n j).unique g,as_text]

theorem fetch_append (b : m.R.len i ≤ j*n) (t : m.R.len x.code ≤ n) :
    ∃ u, m.R.len u ≤ (j+1)*n ∧ fetch u n j = x ∧
      ∀ k, k < j → fetch u n k = fetch i n k := by
  obtain ⟨u,e,q,s⟩ := glue_end (short _) b t
  refine ⟨u,by rw [add_mul,one_mul]; exact e,fetch_slice s,?_⟩
  intro k l
  have h := mul_le_mul_of_nonneg_right (step l) (nn n)
  rw [add_mul,one_mul] at h
  unfold fetch
  rw [(cell_slice u n k).unique ((q.move h).mp (cell_slice i n k))]

theorem code_shorter (e : size x < size y) : (x.code:m.X) < y.code := by
  exact lreflect (by rw [word_len,word_len]; counting)

theorem text_size (i : m.X) : size (text i) ≤ i := by
  by_cases e : coded i
  · exact (size_code _).trans (read_text e).le
  rw [text,dif_neg e,se]; exact nn _

theorem before_text (g : size x < size (text i)) : (x.code : m.X) < i := by
  by_cases e : coded i
  · exact (code_shorter g).trans_eq (read_text e)
  rw [text,dif_neg e,se] at g
  exact (g (nn _)).elim


end
end Rank.Warp

