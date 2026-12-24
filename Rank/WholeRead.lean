import Rank.Whole

/-!
# Reading and submitting an unsegmented proof
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {R : Rating h U} {I : m.Source}


theorem Whole.top (a : r.b = 0) (b : r.m = size w) : r.top = size w := by
  change r.b+r.m=_
  rw [a,b,zero_add]

theorem flat_read (R : Rating h U) (e : I.p = w.code) (d : I.flat U) :
    ∃ x : Text h, x.code=I.a ∧ (W h).stream.accept R.labels w x := by
  obtain ⟨_,_,f,_,r',_,a,b,blk,ok⟩ := (flat_iff e).mp d
  have eq := Whole.top a b
  obtain ⟨s,y,line,_,x,q,k⟩ := (final_iff e).mp f
  obtain ⟨p,t⟩ := at_exists w (nn s.start) (line.le.trans line.hi.le)
  have o := line.position q t
  rw [y] at o
  have finish := (At.whole w).unique o
  refine ⟨x,k,⟨.inr ⟨_,finish⟩,?_⟩,line.nosep q,p,t.breakAt.mp line.begins,finish⟩
  intro v u part
  obtain ⟨i,r,mv,mu,hi⟩ := (At.whole w).segment part
  have d' : r'.b ≤ i.stop := by rw [a]; exact nn _
  have u' : i.stop < r'.top := by rw [eq]; exact hi
  obtain ⟨le,_,checked⟩ := blk.all_checked ok r d' u'
  exact r.accepted blk R mu ⟨le,u'.le⟩ mv checked

theorem flat_word (h : m.Upper) (f : I.flat U) : ∃ w : Text h, I.p=w.code := by
  rw [Input.flat,someL] at f
  obtain ⟨n,_,y⟩ := f
  rw [all_cons,num_iff] at y
  obtain ⟨w,t,_⟩ := from_code h y.1
  exact ⟨w,t.symm⟩

theorem Rating.flat_read (R : Rating h U) {p a : m.X}
    (f : m.R.sat (Blocks.pair p a) (Flat.functional U)) : R.accepts p a := by
  obtain ⟨σ,d,g⟩ := (Flat.functional_iff U _ _ _).mp f
  let I : m.Source := Flat.values U m.R σ
  obtain ⟨w,e⟩ := flat_word (I := I) h g
  obtain ⟨x,t⟩ := Print.flat_read (I := I) R e g
  have k : R.accepts (σ 0) (σ 1) := ⟨w,x,e.symm,t⟩
  rw [d.1 0 (by omega),d.1 1 (by omega)] at k
  exact k

theorem whole_submit (f : Good R w) (b : LastLine w x s)
    (e : I.p = w.code) (t : I.a = x.code) (z : I.sizeLimits U (size w))
    (r : m.Page) (q : r.toInput = I) (g : Block w r)
    (l : r.b=0) (u : r.top=size w) (P : Ideal R w)
    (v : ∀ e k, k ≤ U.level → r.state e k = P.tape e k) :
    I.flat U := by
  have d := f.legal b.eq b.line.ends
  rw [flat_iff e,final_iff e]
  have m' : r.m = size w := by
    change r.b+r.m=size w at u; rwa [l,zero_add] at u
  refine ⟨b.large,z,⟨s,b.eq,b.line,b.live,x,b.atPos,t.symm⟩,d,r,q,l,m',g,?_⟩
  apply g.complete_lines ⟨_,b.eq.trans u.symm,b.line.ends⟩ (.inl l)
  exact fun _ y t => f.check g l P v y t


end
end Rank.Print

