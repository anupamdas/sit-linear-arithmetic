import Rank.Tester

/-!
# Separator positions, including the possibility of missing lines
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U}


abbrev sep (h : m.Upper) := tag h .sep
def Bar (w : Text h) (i : m.X) : Prop := m.lang.token w.code i .sep
def Beg (w : Text h) (i : m.X) : Prop :=
  i = 0 ∨ ∃ j, j+1 = i ∧ Bar w j

/-- A possible segment includes the degenerate case of an empty line.
The numbered-line check must exclude such segments, even in a model. -/
structure RangeLine (w : Text h) (s : m.Pos) : Prop where
  le : s.start ≤ s.stop
  hi : s.stop < size w
  begins : Beg w s.start
  ends : Bar w s.stop
  clean : ∀ i, s.start ≤ i → i < s.stop → ¬ Bar w i

variable {I : m.Source}

theorem begins (e : I.p = w.code) (l : i ≤ size w) :
    I.beginning i ↔ Beg w i := by
  rw [Input.beginning,e,eitherL,leq,zero,inside (l.trans (width_le _))]
  apply or_congr Iff.rfl
  apply exists_congr
  intro j
  rw [bothL,leq,lsucc]
  exact ⟨And.right,fun t => ⟨(lt_add_one j).trans_eq t.1,t⟩⟩

theorem line (e : I.p = w.code) (l : s.stop < size w) :
    I.line s ↔ RangeLine w s ∧ s.start < s.stop := by
  rw [Input.line,all_cons,all_cons,all_cons,all_cons,all_nil,and_true,Span.nonempty,llt,
    e,windowL]
  constructor
  · rintro ⟨b,a,d,g⟩
    exact ⟨⟨b.le,l,(begins e (b.trans l).le).mp a,d,fun i y z =>
      g i ((z.trans l).le.trans (width_le _)) z y⟩,b⟩
  · rintro ⟨p,b⟩
    exact ⟨b,(begins e (b.trans l).le).mpr p.begins,p.ends,fun i _ z y => p.clean i y z⟩

theorem At.breakAt (a : At w ⟨0,i⟩ p) : Beg w i ↔ (W h).stream.breakAt p := by
  have e : size p = i := (zero_add _).symm.trans a.end_eq
  constructor
  · rintro (t|⟨j,u,q⟩)
    · exact .inl ((size_zero_iff _).mp (e.trans t))
    obtain ⟨y,z,rfl,_,s⟩ := a.cut (nn j) (show j ≤ i from le_self_add.trans u.le)
    subst i
    exact .inr ⟨y,congrArg (y ⋄ ·) (s.unique ((At.one w
      (lt_add_one j |>.trans_le a.bound) .sep).mp q))⟩
  · rintro (rfl|⟨y,rfl⟩)
    · exact .inl (e.symm.trans (se h))
    obtain ⟨j,_,_,_,v⟩ := a.split
    have u : j+size (sep h) = i := v.end_eq
    rw [show size (sep h) = 1 from st ..] at u
    clear e
    subst i
    exact .inr ⟨j,rfl,(At.one w ((lt_add_one j).trans_le a.bound) .sep).mpr v⟩

theorem At.clean (a : At w s x) :
    (∀ i, s.start ≤ i → i < s.stop → ¬ Bar w i) ↔ NoSep x := by
  constructor
  · rintro p ⟨l,r,e⟩
    have f : x = l ⋄ sep h ⋄ r := e.trans (Sharp.assoc ..)
    clear e
    subst x
    obtain ⟨u,d,q,_⟩ := a.locate
    have z := q.end_eq
    rw [show size (sep h) = 1 from st ..] at z
    have j : u.start < s.stop := (lt_add_one _).trans_le (z.le.trans d.2)
    apply p _ d.1 j
    apply (At.one w (j.trans_le a.bound) _).mpr
    rw [z]
    exact q
  · intro g i l b d
    have q := (At.one w (b.trans_le a.bound) .sep).mp d
    obtain ⟨p,r,e⟩ := a.part_of q ⟨l,step b⟩
    exact g ⟨p,r,e.trans (Sharp.assoc ..).symm⟩

theorem RangeLine.nosep (d : RangeLine w s) (a : At w s x) : NoSep x :=
  a.clean.mp d.clean


end
end Rank.Print

