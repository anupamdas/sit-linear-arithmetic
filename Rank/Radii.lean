import Rank.TextSearch

/-!
# Signed distances of non-tick positions from multiples of the page width
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {u v w : T m} {r b c d i j : m.X}


def Near (r c i : m.X) := ∃ t, Mult r t ∧ t ≤ i+c ∧ i ≤ t+c

omit [Engine.Wide m] in
theorem Near.weaken {d : m.X} (h : Near r c i) (g : c ≤ d) : Near r d i := by
  obtain ⟨t,a,b,f⟩ := h
  exact ⟨t,a,by counting,by counting⟩

omit [Engine.Wide m] in
theorem Near.exact (g : Mult r i) (c : m.X) : Near r c i :=
  ⟨_,g,le_self_add,le_self_add⟩

omit [Engine.Wide m] in
theorem Near.small (r : m.X) (h : i ≤ c) : Near r c i :=
  ⟨_,.zero _,nn _,by simpa using h⟩

omit [Engine.Wide m] in
theorem Near.add (h : Near r c i) (g : Near r d j) : Near r (c+d) (i+j) := by
  obtain ⟨u,a,b,f⟩ := h
  obtain ⟨v,e,q,z⟩ := g
  exact ⟨u+v,a.add e,by counting,by counting⟩

omit [Engine.Wide m] in
theorem Near.minus (h : Near r c (i+j)) (g : Near r d j) : Near r (c+d) i := by
  obtain ⟨u,⟨s,rfl⟩,b,f⟩ := h
  obtain ⟨v,⟨t,rfl⟩,q,z⟩ := g
  rcases le_total t s with e|e
  · obtain ⟨k,rfl⟩ := diff e
    rw [add_mul] at b f
    exact ⟨k*r,⟨_,rfl⟩,by counting,by counting⟩
  exact .small _ (by counting [mul_le_mul_of_nonneg_right e (nn r)])

omit [Engine.Wide m] in
theorem Near.minus' (h : Near r c (i+j)) (g : Near r d i) : Near r (c+d) j :=
  (show Near r c (j+i) from add_comm i j ▸ h).minus g

omit [Engine.Wide m] in
theorem Near.move (h : Near r c i) (g : Mult r j) : Near r c (j+i) := by
  simpa using (Near.exact g 0).add h

def Band (r c : m.X) (w : T m) := Near r c (size w) ∧
  ∀ i, i < size w → ¬m.lang.token w.code i .tick → Near r c i

theorem Band.weaken (h : Band r c w) (e : c ≤ d) : Band r d w :=
  ⟨h.1.weaken e,fun i l q => (h.2 i l q).weaken e⟩

theorem Band.length (r : m.X) (h : size w ≤ c) : Band r c w :=
  ⟨.small _ h,fun _ l _ => .small _ (l.le.trans h)⟩

theorem Band.tag (r : m.X) (δ : Tok) : Band r 1 (tok m δ) :=
  .length _ (st _ _).le

theorem front (u v : T m) : At (u ⋄ v) ⟨0,size u⟩ u := by
  obtain ⟨_,_,_,a,_⟩ := (At.whole (u ⋄ v)).split
  rwa [a.left_size]

theorem back (u v : T m) : At (u ⋄ v) ⟨size u,size (u ⋄ v)⟩ v := by
  obtain ⟨_,_,_,a,b⟩ := (At.whole (u ⋄ v)).split
  rwa [a.left_size]

theorem initial (l : i < size u) (v : T m) (δ : Tok) :
    m.lang.token (u ⋄ v).code i δ ↔ m.lang.token u.code i δ := by
  simpa only [zero_add] using (front u v).letter l δ

theorem after (l : i < size v) (u : T m) (δ : Tok) :
    m.lang.token (u ⋄ v).code (size u+i) δ ↔ m.lang.token v.code i δ :=
  (back u v).letter l δ

theorem Band.attach (h : Band r c u) (g : Band r d v)
    (e : Near r b (size u)) (l : b+d ≤ c) : Band r c (u ⋄ v) := by
  refine ⟨by rw [cat]; exact (e.add g.1).weaken l,?_⟩
  intro k t z
  rcases lt_or_ge k (size u) with a|a
  · exact h.2 k a (fun q => z ((initial a _ _).mpr q))
  obtain ⟨i,rfl⟩ := diff a
  rw [cat] at t
  have a : i < size v := (add_lt_add_iff_left _).mp t
  exact (e.add (g.2 i a (fun q => z ((after a _ _).mpr q)))).weaken l

theorem Band.join (h : Band r c u) (g : Band r d v) : Band r (c+d) (u ⋄ v) :=
  (h.weaken le_self_add).attach g h.1 le_rfl

theorem Band.aligned (h : Band r c u) (g : Band r c v) (e : Mult r (size u)) :
    Band r c (u ⋄ v) := h.attach g (.exact e 0) (zero_add _).le


end
end Rank.Warp

