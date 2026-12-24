import Rank.Glue

/-!
# Fields and transport by bit intervals
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {t u i j w v x a b n p q : m.X}


def Slice (t i w v : m.X) :=
  m.R.len v ≤ w ∧ ∀ k, k < w → (Sharp.Bit m.R t (i+k) ↔ Sharp.Bit m.R v k)

theorem read_iff (h : w ≤ m.R.len p) : m.lang.read p t i w v ↔ Slice t i w v := by
  simp only [Language.read,bothL,lle,llen,before h,liff,bitL,ladd,Slice]

theorem Slice.unique (a : Slice t i w v) (b : Slice t i w x) : v = x := by
  let n := m.R.len v+m.R.len x
  refine bit_ext (n := n) le_self_add le_add_self ((length_small v).add (length_small x)) ?_
  intro k _
  by_cases l : k < w
  · exact (a.2 _ l).symm.trans (b.2 _ l)
  · exact iff_of_false (fun h => l ((bit_limit h).trans_le a.1))
      (fun h => l ((bit_limit h).trans_le b.1))

theorem slice_exists (t i : m.X) (h : Small w) : ∃ v, Slice t i w v := by
  obtain ⟨r,e⟩ := edge_exists h
  obtain ⟨v,l,g⟩ := edge_remainder e (m.R.msp t i)
  exact ⟨v,l,fun k f => (bit_shift t i k (h.mono f.le)).symm.trans (low e f g)⟩

def Coincide (t u a b w : m.X) :=
  ∀ k, k < w → (Sharp.Bit m.R t (a+k) ↔ Sharp.Bit m.R u (b+k))

theorem Coincide.symm (g : Coincide t u a b w) : Coincide u t b a w :=
  fun k f => (g k f).symm

theorem Coincide.cut (g : Coincide t u a b w)
    (z : j+n ≤ w) : Coincide t u (a+j) (b+j) n := by
  intro k l
  rw [add_assoc,add_assoc]
  exact g _ (by counting)

theorem Coincide.transfer (g : Coincide t u a b w) :
    Slice t a w v ↔ Slice u b w v :=
  ⟨fun h => ⟨h.1,fun _ l => (g _ l).symm.trans (h.2 _ l)⟩,
    fun h => ⟨h.1,fun _ l => (g _ l).trans (h.2 _ l)⟩⟩

theorem read_congr (g : Coincide t u a b w)
    (h : w ≤ m.R.len p) (r : w ≤ m.R.len q) :
    m.lang.read p t a w v ↔ m.lang.read q u b w v :=
  (read_iff h).trans (g.transfer.trans (read_iff r).symm)

theorem glue_end (l : Small j) (ht : m.R.len t ≤ j) (hv : m.R.len v ≤ w) :
    ∃ u, m.R.len u ≤ j+w ∧ Coincide t u 0 0 j ∧ Slice u j w v := by
  obtain ⟨u,b,lo,hi⟩ := glue l ht v
  refine ⟨u,b.trans (by gcongr),?_,hv,?_⟩
  · simpa only [Coincide,zero_add] using (show ∀ i, i < j → (Sharp.Bit m.R t i ↔
      Sharp.Bit m.R u i) from fun i g => (lo i g).symm)
  intro k hk
  by_cases s : Small k
  · exact hi k s
  · exact iff_of_false (fun h => s ((length_small u).mono (le_add_self.trans (bit_limit h).le)))
      (fun h => s ((length_small v).mono (bit_limit h).le))

theorem Coincide.move (g : Coincide t u 0 0 w) (h : i+n ≤ w) :
    Slice t i n v ↔ Slice u i n v := by
  simpa only [zero_add] using (g.cut h).transfer (v := v)

theorem Local.slice {A : Type} [Variables m A] {t i w v : A → m.X}
    (ht : m.Local t) (hi : m.Local i) (hw : m.Local w) (hv : m.Local v)
    (b : ∀ a, w a ≤ m.R.len p) :
    m.Scan (fun x => Slice (t x) (i x) (w x) (v x)) :=
  ((Local.fixed p).read ht hi hw hv).congr (fun a => read_iff (b a))


end
end Rank.Engine

