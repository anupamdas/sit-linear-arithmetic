import Rank.Load

/-!
# The last marker and submission of a single ordinary block
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U} {L : Marks w} {I : m.Source}


theorem make_assignment (x : Text h) (a : m.X) (D : Directory m)
    (P : Ideal R x) (z : m.R.len i ≤ size x) (d : D.size (size x)) :
    ∃ σ, Blocks.Varies m.R (Blocks.pair x.code a) σ U.count ∧
      ∀ j, j < U.count → (onValues U m.R σ).tapes j = load i D P j := by
  let σ : Val m.X := fun j => if j < 2 ∨ U.count+2 ≤ j then Blocks.pair x.code a j
    else load i D P (j-2)
  refine ⟨σ,⟨fun _ e => if_pos e,?_⟩,?_⟩
  · intro j l g
    have b := load_bound z D P d (j-2)
    rw [show σ j = _ from if_neg (by omega : ¬(j < 2 ∨ U.count+2 ≤ j))]
    exact (lreflect (b.trans_lt (cap x a))).le
  · intro j l
    simp only [onValues,l,if_true,σ,if_neg (by omega : ¬(j+2 < 2 ∨ U.count+2 ≤ j+2)),
      Nat.add_sub_cancel]

structure LastLine (w x : Text h) (s : m.Pos) : Prop where
  eq : s.stop+1 = size w
  line : RangeLine w s
  atPos : At w s x
  formed : Formed x

theorem LastLine.large (v : LastLine w x s) : 3 ≤ size w := by
  counting [v.eq,v.atPos.end_eq,form_size v.formed,nn s.start]

theorem LastLine.live (v : LastLine w x s) : s.start < s.stop :=
  v.atPos.nonempty_iff.mpr v.formed.1.1.ne

theorem get_last (p : (W h).stream.accept R.labels w x) : ∃ s, LastLine w x s := by
  have hx := Good.form (R := R) p.1 ((W h).stream.accept_member _ p)
  obtain ⟨_,clean,r,b,e⟩ := p
  change w = (r ⋄ x) ⋄ sep h at e
  have a := At.whole w
  have t : At w ⟨0,size w⟩ ((r ⋄ x) ⋄ sep h) := e ▸ a
  obtain ⟨j,_,_,q,z⟩ := t.split
  obtain ⟨i,_,c,v,u⟩ := q.split
  have k : j+size (sep h) = size w := z.end_eq
  rw [show size (sep h) = 1 from st ..] at k
  have y := (lt_add_one j).trans_eq k
  exact ⟨⟨i,j⟩,k,⟨c,y,v.breakAt.mpr b,(At.one _ y _).mpr (by rw [k]; exact z),u.clean.mpr clean⟩,u,hx⟩

theorem LastLine.mask (_v : LastLine w x s) :
    ∃ t, m.R.len t ≤ size w ∧ ∀ i, i < size w → (Sharp.Bit m.R t i ↔ i=s.stop) :=
  ((Local.id m).eq (Local.fixed s.stop)).comp h (size_small w)

theorem submit (f : Good R w) (b : LastLine w x s)
    (e : I.p = w.code) (t : I.a = x.code) (z : I.sizeLimits U (size w))
    (a : ∀ i, i < size w → (I.marks i ↔ i=s.stop))
    (r : m.Page) (q : r.toInput = I) (g : Block w r)
    (l : r.b=0) (u : r.top=size w) (P : Ideal R w)
    (v : ∀ e k, k ≤ U.level → r.state e k = P.tape e k) :
    I.proof U := by
  have d := f.legal b.eq b.line.ends
  rw [proof e,last e]
  refine ⟨b.large,z,⟨s,b.eq,(a _ b.line.hi).mpr rfl,b.line,b.live,x,b.atPos,t.symm⟩,d,?_⟩
  intro i y j
  have eq := (a _ y).mp j
  subst i
  have k : s.stop+1 = r.top := b.eq.trans u.symm
  rw [ending e d b.line.hi]
  refine ⟨r,q,g,b.line.ends,.inl l,?_,k.symm,?_⟩
  · intro j _ z m'
    exact z.ne ((a j (z.trans b.line.hi)).mp m')
  · apply g.complete_lines ⟨_,k,b.line.ends⟩ (.inl l)
    exact fun _ y t => f.check g l P v y t


end
end Rank.Print

