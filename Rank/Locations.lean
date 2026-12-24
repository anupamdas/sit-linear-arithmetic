import Rank.Nibble

/-!
# Cuts and contiguous spans at arbitrary model positions
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos}


/-- The empty span is allowed for pattern arguments and cuts.
The spelling is always a genuine word of the original model. -/
structure At (w : Text h) (s : m.Pos) (x : Text h) : Prop where
  sub : Sharp.Slice w s.start x
  end_eq : s.start + size x = s.stop

theorem size_zero_iff (x : Text h) : size x = 0 ↔ x = empty h := by
  refine ⟨fun e => ?_,by rintro rfl; exact se h⟩
  apply Sharp.digit_ext (e.trans (se h).symm)
  intro j l
  exact (l (by rw [show (W h).h.size x = 0 from e]; exact nn j)).elim

theorem size_pos {x : Text h} : 0 < size x ↔ x ≠ empty h :=
  (lt_iff_le_and_ne.trans (and_iff_right (nn _))).trans
    (not_congr (eq_comm.trans (size_zero_iff _)))

theorem At.whole (w : Text h) : At w ⟨0,size w⟩ w := by
  refine ⟨?_,zero_add _⟩
  have t := Sharp.whole_slice w
  rw [(W h).h.emb_zero] at t
  exact t

theorem at_exists (w : Text h) (a : i ≤ j) (b : j ≤ size w) :
    ∃ x, At w ⟨i,j⟩ x := by
  obtain ⟨n,e⟩ := diff a
  have g : (W h).O.le ((W h).R.addFn i n) ((W h).h.size w) := by
    rw [add,e]
    exact b
  obtain ⟨x,h,t⟩ := Sharp.slice_exists (x := w) g
  exact ⟨x,h,by change i+size x=j; rw [show size x=n from t,e]⟩

theorem At.le (a : At w s x) : s.start ≤ s.stop := le_self_add.trans a.end_eq.le
theorem At.bound (a : At w s x) : s.stop ≤ size w := by
  have l := a.sub.bound
  rw [add] at l
  rw [← a.end_eq]
  exact l
theorem At.cap (a : At w s x) : s.stop ≤ m.R.len w.code := a.bound.trans (width_le _)
theorem At.inside (a : At w s x) : Sharp.Inside x w :=
  let ⟨l,q,e,_⟩ := a.sub
  ⟨l,q,e⟩

theorem At.unique (a : At w s x) (b : At w s y) : x = y :=
  a.sub.unique b.sub (add_left_cancel (a.end_eq.trans b.end_eq.symm))

theorem At.nonempty_iff (a : At w s x) : s.nonempty ↔ x ≠ empty h := by
  rw [Span.nonempty,llt,← a.end_eq,← size_pos]
  constructor <;> intro l <;> counting

theorem At.split (a : At w s (x ⋄ y)) :
    ∃ i, s.start ≤ i ∧ i ≤ s.stop ∧ At w ⟨s.start,i⟩ x ∧ At w ⟨i,s.stop⟩ y := by
  obtain ⟨p,z,l,k⟩ := a.sub
  have f := a.end_eq
  rw [cat,← add_assoc] at f
  refine ⟨s.start+size x,le_self_add,le_self_add.trans f.le,
    ⟨⟨p,y ⋄ z,by rw [l,Sharp.assoc],k⟩,rfl⟩,⟨⟨p ⋄ x,z,?_,?_⟩,f⟩⟩
  · rw [l,Sharp.assoc,Sharp.assoc]
  · exact (cat p x).trans (congrArg (·+size x) k)

theorem At.cut (a : At w s x) (l : s.start ≤ i) (b : i ≤ s.stop) :
    ∃ y z, x = y ⋄ z ∧ At w ⟨s.start,i⟩ y ∧ At w ⟨i,s.stop⟩ z := by
  obtain ⟨d,f⟩ := diff l
  have g : d ≤ size x := (add_le_add_iff_left _).mp (f.le.trans (b.trans a.end_eq.ge))
  obtain ⟨y,z,q,hz⟩ := Sharp.size_cut x g
  subst x
  obtain ⟨j,_,_,p,r⟩ := a.split
  have d : s.start+size y = j := p.end_eq
  have e : j = i := d.symm.trans ((congrArg (s.start+·) hz).trans f)
  rw [e] at p r
  exact ⟨y,z,rfl,p,r⟩

theorem At.join (a : At w ⟨i,j⟩ x) (b : At w ⟨j,k⟩ y) : At w ⟨i,k⟩ (x ⋄ y) := by
  obtain ⟨z,t⟩ := at_exists w (show i ≤ k from a.le.trans b.le) b.bound
  obtain ⟨_,_,rfl,u,v⟩ := t.cut a.le b.le
  rw [a.unique u,b.unique v]
  exact t

theorem At.empty_iff (a : At w s x) : s.start = s.stop ↔ x = empty h := by
  rw [← size_zero_iff,← a.end_eq]
  constructor <;> intro t <;> counting


end
end Rank.Print

