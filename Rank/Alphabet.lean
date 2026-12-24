import Rank.ReadProof

/-!
# Sharp definability of the raw alphabet condition on formula factors
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U} {L : Marks w} {I : m.Source}


open Sharp.Grammar

theorem Legal.onSpan (p : Legal x) (a : At w s x) (l : s.start ≤ i) (g : i < s.stop) :
    ∃ t, m.lang.token w.code i t := by
  obtain ⟨j,rfl⟩ := diff l
  have k : j < size x := (add_lt_add_iff_left s.start).mp (g.trans_eq a.end_eq.symm)
  obtain ⟨t,y⟩ := p j k
  exact ⟨t,(a.letter k _).mpr y⟩

theorem Legal.cat (p : Legal x) (q : Legal y) : Legal (x ⋄ y) := by
  obtain ⟨j,_,_,a,b⟩ := (At.whole (x ⋄ y)).split
  intro i l
  rcases lt_or_ge i j with t|t
  · exact p.onSpan a (nn i) t
  · exact q.onSpan b t l

theorem Legal.tag (t : Tok) : Legal (tag h t) := by
  intro i l
  have b := l.trans_eq (st h t)
  have e : i=0 := by counting [nn i]
  refine ⟨t,(At.one _ l t).mpr ?_⟩
  have q := At.whole (Print.tag h t)
  rw [e,zero_add]
  rw [st] at q
  exact q

theorem Legal.name (p : x.isName) : Legal x := by
  have u := At.whole x
  obtain ⟨i,_,d,_,f,g⟩ := u.name_iff.mp (u.name.mpr p)
  intro j l
  rcases (next_iff.mp (l.trans_eq d.symm)).eq_or_lt with rfl|b
  · exact ⟨_,f⟩
  · exact ⟨_,g _ (nn _) b⟩

theorem Atomic.legal (p : Atomic x) : Legal x := by
  cases p with
  | zero u => exact (Legal.tag _).cat (.name u)
  | two _ u v => exact (Legal.tag _).cat ((Legal.name u).cat (.name v))
  | three _ u v z => exact (Legal.tag _).cat ((Legal.name u).cat ((Legal.name v).cat (.name z)))

def alphabet := Tok.v :: .tick :: .sep :: formTags

theorem legal_iff (w : Text h) : Legal w ↔
    ∀ x, Sharp.Inside x w → size x = (W h).R.emb 1 → ∃ t ∈ alphabet, x = tag h t := by
  constructor
  · intro p x q b
    obtain ⟨s,_,a⟩ := (At.whole w).factor q
    have d := a.end_eq
    rw [b,(W h).h.emb_one] at d
    change s.start+1=s.stop at d
    have l := (lt_add_one s.start).trans_le (d.le.trans a.bound)
    obtain ⟨t,e⟩ := p s.start l
    have z := (At.one _ l _).mp e
    rw [d] at z
    exact ⟨t,by cases t <;> decide,a.unique z⟩
  · intro p i l
    obtain ⟨x,a⟩ := at_exists w (lt_add_one i).le (step l)
    have b : i+size x = i+1 := a.end_eq
    obtain ⟨t,_,rfl⟩ := p _ a.inside ((add_left_cancel b).trans (W h).h.emb_one.symm)
    exact ⟨t,(At.one _ l _).mpr a⟩

theorem legal_def {Γ : Ctx m.X} {u : Γ.X → Text h} (a : Sharp.Counted (W h) Γ u) :
    Sharp.Pred m.R Γ (fun y => Legal (u y)) := by
  refine Sharp.Pred.congr ?_ (fun y => (legal_iff (u y)).symm)
  apply a.allInside
  intro Δ r _ y q
  apply (q.toWordDef.size.eqS (Num.emb (W h).h _ 1)).imp
  apply Sharp.Counted.anyTag (m := W h)
  exact fun t => q.toWordDef.eq (.word _ _ [t])


end
end Rank.Print

