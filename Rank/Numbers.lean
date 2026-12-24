import Rank.LineCheck

/-!
# Every separator has a unique rank and all ranks are attained
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U}


theorem scan_bar (w : Text h) : m.Scan (Bar w) := by
  change m.Scan (fun i => Bar w i)
  simp only [Bar,token,nibble]
  scanning

abbrev Marks (w : Text h) := Ledger m (size w) (Bar w)

theorem numbers (w : Text h) : Nonempty (Marks w) := (scan_bar w).ledger h (size_small w)

theorem line_hit (e : r.p = w.code) (i : m.X) :
    Hit r .line i ↔ Bar w (r.b+i) := by
  unfold Hit Bar
  rw [e,token]
  constructor
  · rintro ⟨v,_,t,u⟩
    obtain ⟨d,l,rfl⟩ := (occurs ..).mp u
    have f : d = .sep := List.mem_singleton.mp l
    subst d
    exact t
  · intro b
    exact ⟨_,by change (↑(13:ℕ):m.X) ≤ 13; simp,b,(occurs ..).mpr ⟨_,List.mem_singleton_self _,rfl⟩⟩

theorem full_delta (L : Marks w) (a : At w s x) :
    L.Delta s.start s.stop (volume .line x) := by
  let r : m.Page := ⟨⟨w.code,0,fun _ => 0⟩,0,size w,0,0,0⟩
  have e : Hit r .line = Bar w := by
    funext i
    rw [show Hit r .line i = Bar w (r.b+i) from propext (line_hit rfl i)]
    change Bar w (0+i) = _
    rw [zero_add]
  let L' : Book r .line := ⟨L.f,L.small,L.scan,L.bound,L.init,by rw [e]; exact L.step⟩
  exact delta_volume L' a rfl (zero_add _) (zero_add _) a.bound

theorem Block.count (g : Block w r) (L : Marks w) (u : r.b ≤ i) (v : i ≤ r.top) (j : m.X) :
    r.count .line i j ↔ L.Delta i r.top j := by
  obtain ⟨z,e⟩ := diff u
  obtain ⟨y,a⟩ := at_exists w v g.high
  obtain ⟨H⟩ := g.setup.book .line h
  have b : z ≤ r.m := (add_le_add_iff_left r.b).mp (e.le.trans v)
  have q := delta_volume H a g.eq e (show r.b+r.m=r.top from rfl) le_rfl
  have t := full_delta L a
  rw [g.setup.count g.digits H h (g.good _)]
  constructor
  · rintro ⟨k,_,d,f⟩
    have eq : k=z := add_left_cancel (d.trans e.symm)
    subst k
    rw [f.unique q]
    exact t
  · intro d
    exact ⟨z,b,e,by rw [d.unique t]; exact q⟩

namespace Marks
variable (L : Marks w)

theorem rise (d : i < size w) (f : Bar w i) : L.Delta i (i+1) 1 :=
  ((L.step i d).resolve_right (fun b => b.1 f)).2.symm

theorem mono (a : i ≤ j) (b : j ≤ size w) : L.f i ≤ L.f j :=
  let ⟨u,d,_⟩ := L.diff a b
  le_self_add.trans (show L.f i+u=L.f j from d).le

theorem strict (a : i < j) (b : j ≤ size w) (u : Bar w i) : L.f i < L.f j := by
  have e : L.f i+1 = L.f (i+1) := rise L (a.trans_le b) u
  exact (lt_add_one _).trans_le (e.le.trans (mono L (step a) b))

theorem same (a : i ≤ j) (b : j ≤ size w) (u : ∀ k, i ≤ k → k < j → ¬Bar w k) :
    L.f i = L.f j := by
  have s := (L.at_graph (Local.id m) (.fixed (L.f i)))
  symm
  refine s.up (L.small.mono b) a rfl ?_
  intro k z d f
  exact (((L.step k (d.trans_le b)).resolve_left (fun t => u k z d t.1)).2).trans f

theorem select (a : i ≤ j) (b : j ≤ size w) (d : L.f i + k < L.f j) :
    ∃ v, i ≤ v ∧ v < j ∧ Bar w v ∧ L.Delta (v+1) j k := by
  have s : m.Scan (fun a => L.f a + k ≥ L.f j) :=
    L.use (Local.id m) (Q := fun _ t => t+k ≥ L.f j) (by scanning)
  obtain ⟨v,e,t,f⟩ := s.least (L.small.mono b) (le_self_add : L.f j ≤ L.f j + k)
  have vi : i < v := by
    by_contra! y
    exact d (t.trans (add_le_add (mono L y (a.trans b)) le_rfl))
  obtain ⟨v,rfl⟩ := pred ((nn _).trans_lt vi)
  have l := lt_of_not_ge (f v (lt_add_one v))
  have z := (lt_add_one v).trans_le (e.trans b)
  rcases L.step v z with ⟨g,p⟩|⟨_,p⟩
  · refine ⟨v,next_iff.mp vi,(lt_add_one _).trans_le e,g,?_⟩
    unfold Ledger.Delta
    exact le_antisymm (by rw [p,add_right_comm]; exact step l) t
  · exact (l (p ▸ t)).elim

end Marks


end
end Rank.Print

