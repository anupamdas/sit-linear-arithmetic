import Pair.Unary
import Pair.Rows
import Pair.Tape

/-!
# Exactness of the pairwise halving counter

The certificate stores a unary mask for every row. Existence uses bit
comprehension with a sharp test for being below the corresponding row
total. Soundness only needs induction on the positions of a fixed tape
and the sharp predicates for the totals. No induction on the existence
of a tape, or choice of a standard length for the input, is used.
-/
namespace Rank.PairScan
open SIT Engine
noncomputable section
variable {m : Engine} {n i j u v r s z : m.X} {P : m.X → Prop} {K : m.X → m.X}

theorem field.unique (a : field n v i r) (b : field n v i s) : r = s := by
  rcases lt_trichotomy r s with h|e|h
  · have l := h.trans_le b.1
    exact (lt_irrefl _ ((a.2 _ l).mp ((b.2 _ l).mpr h))).elim
  · exact e
  · have l := h.trans_le a.1
    exact (lt_irrefl _ ((b.2 _ l).mp ((a.2 _ l).mpr h))).elim

theorem Totals.terminal (d : Totals n u K) : K (m.R.len n) = 0 := by
  have b := d.bound (m.R.len n) le_rfl
  rw [width,cut (x := n) le_rfl] at b
  exact le_antisymm b (nn _)

/-- Every requested slot is marked exactly when its column lies below
the corresponding row answer. Requests are disjoint by slot uniqueness. -/
theorem mask (h : m.Upper) (b : Small n) (d : Totals n u K)
    (g : m.Scan (fun x : m.X × m.X => x.2 < K x.1)) :
    ∃ v, m.R.len v ≤ 2*n ∧ ∀ i, i ≤ m.R.len n → field n v i (K i) := by
  let F (k : m.X) := ∃ i, i ≤ m.R.len n ∧ ∃ j, j < n ∧
    j < width n i ∧ k+j+1=2*width n i ∧ j < K i
  have t : m.Scan F := by
    unfold F width
    apply (length_small n).ex
    apply b.ex_lt
    apply Scan.and
    · scanning
    apply Scan.and
    · scanning
    apply g.pair <;> scanning
  have sm : Small (2*n) := by rw [two_mul]; exact b.add b
  obtain ⟨v,e,q⟩ := t.comp h sm
  refine ⟨v,e,?_⟩
  intro i l
  refine ⟨d.bound _ l,?_⟩
  intro j a
  constructor
  · rintro ⟨k,_,c,p⟩
    obtain ⟨x,_,y,_,b',f,r⟩ := (q k (by counting [nn j,width_le n i])).mp p
    obtain ⟨rfl,rfl⟩ := slot_unique a b' c f
    exact r
  · intro r
    obtain ⟨k,e⟩ := diff (show j+1 ≤ 2*width n i by counting [nn j])
    have c : k+j+1=2*width n i := by counting
    have t : k < 2*n := by counting [nn j,width_le n i]
    exact ⟨k,t.le,c,(q k t).mpr ⟨i,l,j,a.trans_le (width_le n i),a,c,r⟩⟩

theorem make_answer (h : m.Upper) (b : Small n) (d : Totals n u K)
    (g : m.Scan (fun x : m.X × m.X => x.2 < K x.1)) :
    ∃ v, Answer n u v (K 0) := by
  obtain ⟨v,e,f⟩ := mask h b d g
  refine ⟨v,e,f _ (nn _),d.terminal ▸ f _ le_rfl,?_⟩
  intro i l
  have a := f _ l.le
  have c := f _ (step l)
  exact ⟨_,a.1.trans (width_le ..),_,c.1.trans (width_le ..),a,c,d.step i l⟩

/-- The scan uses the threshold graph for K, with all quantified numbers
bounded by a fixed multiple of n. -/
theorem Answer.correct (a : Answer n u v z) (b : Small n) (d : Totals n u K)
    (g : m.Scan (fun x : m.X × m.X => x.2 < K x.1)) : z = K 0 := by
  let F (i : m.X) := ∀ j, j < n → j < width n i → (mark n v i j ↔ j < K i)
  have sm : Small (2*n) := by rw [two_mul]; exact b.add b
  have sf : m.Scan F := by
    unfold F mark width
    apply b.all_lt
    apply Scan.imp
    · scanning
    apply Scan.iff
    · apply sm.ex
      scanning
    exact g
  have eq (i : m.X) (l : i ≤ m.R.len n) (f : F i) : field n v i (K i) :=
    ⟨d.bound _ l,fun j q => f j (q.trans_le (width_le ..)) q⟩
  apply a.2.1.unique
  apply eq 0 (nn _)
  refine sf.down (length_small n) (nn _) ?_ ?_
  · intro j _ l
    rw [d.terminal]
    exact a.2.2.1.2 j l
  intro i _ l ih
  obtain ⟨r,_,s,_,fr,fs,c⟩ := a.2.2.2 i l
  rw [fs.unique (eq _ (step l) ih), ← d.step i l] at c
  intro j _ w
  rw [← c]
  exact fr.2 j w

theorem value_iff (h : m.Upper) (b : Small n) (p : m.Scan P) (L : Ledger m n P) (z : m.X) :
    Value n P z ↔ z = L.f n := by
  constructor
  · rintro ⟨u,v,t,a⟩
    obtain ⟨K,d,e,g⟩ := totals h b L t
    exact (a.correct b d g).trans e
  · intro q
    obtain ⟨u,t⟩ := make_tape h b p
    obtain ⟨K,d,e,g⟩ := totals h b L t
    obtain ⟨v,a⟩ := make_answer h b d g
    exact ⟨u,v,t,by rwa [q,← e]⟩

end
end Rank.PairScan
