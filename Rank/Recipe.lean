import Rank.ColRead

/-!
# Elementary recursion on internal words via a single rectangular table
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


structure Rule (m : Engine) [Engine.Wide m] where
  step : (T m → T m) → T m → T m
  cost : m.X
  ext : ∀ {f g : T m → T m} {w : T m},
    (∀ y, size y < size w → f y = g y) → step f w = step g w
  bound : ∀ {f : T m → T m} {w : T m},
    (∀ y, size y < size w → size (f y) ≤ cost*size y) →
    size (step f w) ≤ cost*size w
  showStep : ∀ {A : Type} [Variables m A] [Boxed m A] {i j : A → m.X} {u v : A → T m},
    m.Dfn i → m.Dfn j → WD u → WD v →
    m.E (fun x => step (prior (i x) (j x)) (u x) = v x)

namespace Rule
variable (R : Rule m)

def Done (z n i : m.X) :=
  ∀ k, k < i → size (fetch z n k) ≤ R.cost*size (text k) ∧
    R.step (prior z n) (text k) = fetch z n k

theorem done_elem {A : Type} [Variables m A] [Boxed m A] {i j k : A → m.X}
    (a : m.Dfn i) (b : m.Dfn j) (c : m.Dfn k) :
    m.E (fun x => R.Done (i x) (j x) (k x)) := by
  unfold Done
  apply Dfn.all_lt c
  apply E.and
  · apply Dfn.le
    · exact (fetch_elem a.lift b.lift (Part.id m).snd.term).size
    words_elem
  exact R.showStep a.lift b.lift (WD.text (Part.id _).snd.term)
    (fetch_elem a.lift b.lift (Part.id _).snd.term)

def StepTo (n i : m.X) := ∃ z, m.R.len z ≤ i*n ∧ R.Done z n i

theorem step_elem (n : m.X) : m.E (R.StepTo n) := by
  have d : m.E (fun i => ∃ z, z < twoPow (i*n) ∧ R.Done z n i) := by
    apply Dfn.ex_lt
    · words_elem
    · apply R.done_elem <;> words_elem
  exact d.congr fun i => exists_congr fun _ => and_congr_left' (le_twoPow _ _).symm

theorem extend (d : R.StepTo n i) (h : 4*(R.cost * i)+1 ≤ n) : R.StepTo n (i+1) := by
  obtain ⟨z,b,e⟩ := d
  let x := R.step (prior z n) (text i)
  have l : size x ≤ R.cost * size (text i) := R.bound fun y t =>
    (e y.code (before_text t)).1.trans (by rw [as_text])
  have u : m.R.len x.code ≤ n := by
    rw [word_len]
    have s := l.trans (mul_le_mul_of_nonneg_left (text_size i) (nn _))
    counting
  obtain ⟨v,t,r,hv⟩ := fetch_append b u
  refine ⟨v,t,?_⟩
  intro k b
  have p : R.step (prior v n) (text k) = R.step (prior z n) (text k) :=
    R.ext fun y a => hv _ ((before_text a).trans_le (next_iff.mp b))
  rw [p]
  rcases (next_iff.mp b).eq_or_lt with rfl|g
  · rw [r]; exact ⟨l,rfl⟩
  · rw [hv k g]; exact e _ g

def width (i : m.X) := 4*(R.cost*i)+1

theorem exists_table (i : m.X) : R.StepTo (R.width i) (i+1) := by
  refine (R.step_elem _).up (nn _) ⟨0,by rw [lzero]; exact nn _,fun k t => (t (nn _)).elim⟩ ?_
  intro j _ l d
  exact R.extend d (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (next_iff.mp l) (nn _)) (nn _)) _)

end Rule


end
end Rank.Warp

