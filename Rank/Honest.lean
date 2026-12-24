import Rank.Alphabet

/-!
# Every ordinary proof has legal nibbles, by sharp factor induction
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U} {L : Marks w} {I : m.Source}


open Sharp.Grammar

theorem below_tag {d : Tok} (u : Sharp.Inside x y) :
    (W h).R.LT x.scale (tag h d ⋄ y).scale := by
  have b : size x ≤ size y := (Sharp.size_le ..).mpr u.le
  have z : size x < size (tag h d ⋄ y) := by rw [cat,st]; counting
  exact fun t => z ((Sharp.size_le ..).mpr t)

theorem legal_form (f : Formed x) : Legal x := by
  apply Sharp.Counted.withWord (m := W h) (Ctx.start m.R) x
  intro Γ r _ σ y hy hw
  have k : Formed x → Legal x := by
    refine hw.inductFactor hy (P := fun _ z => Formed z → Legal z) ?_ ?_
    · intro Δ _ _ _ t
      exact t.form.imp (legal_def t)
    intro a _ ih q
    cases view q with
    | atom z => exact z.legal
    | neg z =>
      exact (Legal.tag _).cat (ih _ (Sharp.Inside.right _ _) (below_tag (.refl _)) z)
    | binary d f g =>
      have l := ih _ ((Sharp.Inside.left _ _).trans (Sharp.Inside.right _ _))
        (below_tag (.left _ _)) f
      have r := ih _ ((Sharp.Inside.right _ _).trans (Sharp.Inside.right _ _))
        (below_tag (.right _ _)) g
      exact (Legal.tag _).cat (l.cat r)
    | quantifier n f =>
      exact (Legal.tag _).cat ((Legal.name n).cat (ih _
        ((Sharp.Inside.right _ _).trans (Sharp.Inside.right _ _)) (below_tag (.right _ _)) f))
    | bounded u v f =>
      have k := ih _ (((Sharp.Inside.right _ _).trans (Sharp.Inside.right _ _)).trans
        (Sharp.Inside.right _ _)) (below_tag ((Sharp.Inside.right _ _).trans
          (Sharp.Inside.right _ _))) f
      exact (Legal.tag _).cat ((Legal.name u).cat ((Legal.name v).cat k))
  exact k f

theorem form_pos (f : Formed x) : 0 < size x := size_pos.mpr f.1.1.ne

theorem atom_size (u : Atomic x) : 2 ≤ size x := by
  cases u with
  | zero b => rw [cat,st]; counting [name_pos b]
  | @two d x y _ b e =>
    rw [cat,st,cat]; counting [name_pos b,nn (size y)]
  | @three d x y z _ b _ _ =>
    rw [cat,st,cat]; counting [name_pos b,nn (size (y ⋄ z))]

theorem form_size (f : Formed x) : 2 ≤ size x := by
  cases view f with
  | atom t => exact atom_size t
  | neg b => rw [cat,st]; counting [form_pos b]
  | binary _ t z =>
    rw [cat,st,cat]; counting [form_pos t,form_pos z]
  | quantifier t z =>
    rw [cat,st,cat]; counting [name_pos t,form_pos z]
  | bounded t v z =>
    rw [cat,st,cat,cat]; counting [name_pos t,name_pos v,form_pos z]

theorem Good.legal (f : Good R w) (z : j+1 = size w) (v : Bar w j) : Legal w := by
  intro i l
  have p : m.Scan (fun a => i ≤ a ∧ Bar w a) :=
    ((Local.fixed i).le (Local.id m)).and (scan_bar w)
  have b := (lt_add_one j).trans_eq z
  obtain ⟨u,k,⟨le,d⟩,t⟩ := p.least ((size_small w).mono b.le)
    ⟨next_iff.mp (l.trans_eq z.symm),v⟩
  obtain ⟨a,q⟩ := findLine (k.trans_lt b) d
  rcases le.eq_or_lt with rfl|l'
  · exact ⟨.sep,d⟩
  obtain ⟨y,g⟩ := at_exists w q.le q.hi.le
  apply (legal_form (f.form (q.member g (At.whole w) q.hi))).onSpan g _ l'
  rcases q.begins with e|⟨j,e,h⟩
  · rw [e]; exact nn _
  have z' := (lt_add_one j).trans_le (e.le.trans q.le)
  rw [← e]
  exact step (lt_of_not_ge (fun a => t j z' ⟨a,h⟩))


end
end Rank.Print

