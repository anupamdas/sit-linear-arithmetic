import Rank.Segmentation

/-!
# Erasing auxiliary data from the actual functional checker
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U} {L : Marks w} {I : m.Source}


def Rating.accepts (R : Rating h U) (p a : m.X) :=
  ∃ w x : Text h, w.code = p ∧ x.code = a ∧ (W h).stream.accept R.labels w x

theorem read_word (R : Rating h U) (e : I.p = w.code) (d : I.proof U) :
    ∃ x : Text h, x.code=I.a ∧ (W h).stream.accept R.labels w x := by
  obtain ⟨_,_,f,z,g⟩ := (proof e).mp d
  obtain ⟨s,y,b,line,_,x,q,k⟩ := (last e).mp f
  obtain ⟨p,t⟩ := at_exists w (nn s.start) (line.le.trans line.hi.le)
  have o := line.position q t
  rw [y] at o
  have finish := (At.whole w).unique o
  refine ⟨x,k,⟨.inr ⟨_,finish⟩,?_⟩,line.nosep q,p,t.breakAt.mp line.begins,finish⟩
  intro v u part
  obtain ⟨a,r,mv,mu,h'⟩ := (At.whole w).segment part
  have l : a.stop ≤ s.stop := next_iff.mp (h'.trans_eq y.symm)
  obtain ⟨r',blk,d',u',f'⟩ := covering e z g line.hi b l
  obtain ⟨le,_,checked⟩ := blk.all_checked f' r d' u'
  exact r.accepted blk R mu ⟨le,u'.le⟩ mv checked

theorem shape_word (h : m.Upper) (f : I.proof U) : ∃ w : Text h, I.p=w.code := by
  rw [Input.proof,someL] at f
  obtain ⟨n,_,y⟩ := f
  rw [all_cons,num_iff] at y
  obtain ⟨w,t,_⟩ := from_code h y.1
  exact ⟨w,t.symm⟩

theorem read_input (R : Rating h U) (f : I.proof U) : R.accepts I.p I.a := by
  obtain ⟨w,e⟩ := shape_word h f
  obtain ⟨x,t⟩ := read_word R e f
  exact ⟨w,x,e.symm,t⟩

theorem Rating.read (R : Rating h U) {p a : m.X}
    (f : m.R.sat (Blocks.pair p a) (functional U)) : R.accepts p a := by
  obtain ⟨σ,d,g⟩ := (functional_iff U _ _ _).mp f
  have k : R.accepts (σ 0) (σ 1) :=
    read_input (I := onValues U m.R σ) R g
  rw [d.1 0 (by omega),d.1 1 (by omega)] at k
  exact k


end
end Rank.Print

