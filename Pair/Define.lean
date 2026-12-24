import Pair.DefineRows

/-!
# Bounded representation of the halving count

The two witnesses are each bounded by the code of the word under test.
The defining formula uses the bit equations themselves. No reduction to a
different counting predicate is used in this representation.
-/

namespace Rank.PairScan
open SIT SIT.Sharp.Uniform Rank.Engine
noncomputable section

theorem value_bounds {m : Engine} {h : m.Upper} {x : Rank.Print.Text h}
    {P : m.X → Prop} {u v z : m.X}
    (t : Tape (Rank.Print.size x) P u) (a : Answer (Rank.Print.size x) u v z) :
    u ≤ x.code ∧ v ≤ x.code := by
  constructor
  · apply le_of_lt
    apply lreflect
    rw [Rank.Print.word_len]
    counting [t.size]
  · apply le_of_lt
    apply lreflect
    rw [Rank.Print.word_len]
    counting [a.1,nn (Rank.Print.size x)]

theorem value_def (ts : List Words.Tok) {Γ : Ctx} {x : WFn Γ} {z : Fn Γ}
    (hx : WNum Γ x) (hz : Num Γ z) :
    Pred Γ (fun m a => Value (m := ofSharp m) (m.h.size (x m a))
      (Sharp.Letters ts m (x m a).raw) (z m a)) := by
  have b : Pred Γ (fun m a => ∃ u, m.O.le u (x m a).code ∧ ∃ v, m.O.le v (x m a).code ∧
      Tape (m := ofSharp m) (m.h.size (x m a)) (Sharp.Letters ts m (x m a).raw) u ∧
      Answer (m := ofSharp m) (m.h.size (x m a)) u v (z m a)) := by
    apply hx.code.bind
    intro Δ s e u hu
    apply (hx.code.lift e).bind
    intro Θ r f v hv
    have d := e.comp f
    exact (Define.tape ts (hx.size.lift d) (hu.lift f) (hx.raw.lift d)).and
      (Define.answer (hx.size.lift d) (hu.lift f) hv (hz.lift d))
  apply b.congr
  intro m a
  refine ⟨fun ⟨u,_,v,_,t,h⟩ => ⟨u,v,t,h⟩,?_⟩
  rintro ⟨u,v,t,h⟩
  obtain ⟨l,r⟩ := value_bounds (m := ofSharp m) (h := m.h) (x := x m a) t h
  exact ⟨u,l,v,r,t,h⟩

end
end Rank.PairScan
