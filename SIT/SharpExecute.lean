import SIT.SharpMove
import SIT.SharpRoundDef
import SIT.SharpVerify

/-!
# Correctness of the bisection trace

The count laws at each fixed stage are obtained by sharp induction on
the rows within that stage. The outer induction in SharpTrace then
applies to the concrete readers of the single completed tape.
-/
namespace SIT.Sharp.Split.Plan
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} (H : R.Models 0)
    {Γ : Ctx D} {x : Γ.X} {σ : Val D} {P : Γ.X → Plan R}
    {p : Plan R} {w t a b i c : D} {side : Bool}

structure Fits (H : R.Models 0) (p : Plan R) : Prop where
  pad : R.le (R.len p.z) (R.len p.pad)
  small : R.le p.m (R.len p.z)
  ksmall : R.le p.k (R.len p.z)
  block : Budget.Block H (R.len p.z) p.b p.r
  jb : R.le (R.mul p.J p.b) (R.len p.z)
  upper : ¬R.le (R.mul (R.succ p.J) p.b) p.m

include H

private theorem count_iff (e : p.ends w t a b)
    (sa : R.le a (R.len p.z)) (sb : R.le b (R.len p.z)) :
    p.counts side w t i c ↔ p.load side w t a b i c := by
  constructor
  · rintro ⟨u,_,v,_,e',h⟩
    obtain ⟨rfl,rfl⟩ := ends_unique H e e'
    exact h
  · exact fun h => ⟨_,sa,_,sb,e,h⟩

private theorem agrees (e : p.ends w t a b) (lt : ¬R.le p.ell t)
    (selected : (p.left w t a b ∧ side = false) ∨ (¬p.left w t a b ∧ side = true)) :
    Agrees R p.m (p.counts side w t) (p.current w (R.succ t)) := by
  intro s _ d
  constructor
  · rintro ⟨u,lu,v,lv,g,f⟩
    obtain ⟨rfl,rfl⟩ := ends_unique H e g
    have tl := H.discrete.trans ((H.discrete.total ..).resolve_right lt) (len_le H _)
    refine .inr ⟨t,tl,rfl,_,lu,_,lv,e,?_⟩
    rcases selected with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact .inl ⟨h,f⟩
    · exact .inr ⟨h,f⟩
  · rintro (⟨bad,_⟩|⟨r,_,eq,u,lu,v,lv,g,next⟩)
    · exact False.elim (H.discrete.succ_ne_zero _ bad)
    cases H.discrete.add_cancel eq
    obtain ⟨rfl,rfl⟩ := ends_unique H e g
    refine ⟨_,lu,_,lv,e,?_⟩
    rcases selected with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact (next.resolve_right (fun v => v.1 h)).2
    · exact (next.resolve_left (fun v => h v.1)).2

private theorem localLaw (hx : Γ.sat σ x) (hd : Def R Γ P)
    (fit : Fits H (P x)) (side : Bool) (a b : D) :
    Blocks.Local R ((P x).predicate side a b) (P x).b ((P x).part side a b) := by
  let e := Γ.ext.comp Γ.push.ext
  have hd' := hd.lift e
  have ha := (Num.last R Γ).lift Γ.push.ext
  have hb := Num.last R Γ.push
  exact Blocks.Part.law H (P := fun y : Γ.push.push.X =>
    (P y.1.1).predicate side y.1.2 y.2) hd'.z hd'.b hd'.r
      (hd'.predicate ha hb side) (Ctx.assign (Ctx.assign hx a) b) fit.block

private theorem countLaw (hx : Γ.sat σ x) (hd : Def R Γ P)
    (fit : Fits H (P x)) (fill : (P x).Filled w) (lt : ¬R.le (P x).ell t)
    (e : (P x).ends w t a b) (sa : R.le a (R.len (P x).z)) (sb : R.le b (R.len (P x).z))
    (side : Bool) :
    PrefixLaw R (P x).m ((P x).predicate side a b) ((P x).counts side w t) := by
  have lc := localLaw H hx hd fit side a b
  have hd' := hd.lift (Γ.ext.comp Γ.push.ext)
  have hw := (Num.last R Γ).lift Γ.push.ext
  have ht := Num.last R Γ.push
  have table := Blocks.verify H (Ctx.assign (Ctx.assign hx w) t)
    (W := fun y : Γ.push.push.X => (P y.1.1).line side y.1.2 y.2)
    hd'.z hd'.J hd'.b (hd'.line hw ht side) lc fit.jb (.inl ⟨rfl,rfl⟩)
    (fun {_ _ _} => line_unique H) (fun _ _ =>
      fill.advance H fit.pad fit.block.fits fit.jb fit.block.pos lt e sa sb lc)
  exact (Blocks.law H lc table fit.block.pos fit.block.fits fit.small fit.upper).congr H
    (fun _ _ => Iff.rfl) (fun _ _ _ => (count_iff H e sa sb).symm)

/-- A filled tape satisfies the trace equations required by the outer
sharp induction. Only reached endpoints need be in range. -/
theorem execute (hx : Γ.sat σ x) (hd : Def R Γ P)
    (fit : Fits H (P x)) (fill : (P x).Filled w) :
    Trace R (P x).z (P x).map (P x).m (P x).k
      ((P x).ends w) ((P x).current w) ((P x).counts false w) ((P x).counts true w) := by
  let l := H.discrete
  refine ⟨.inl ⟨rfl,rfl,rfl⟩,?_,?_⟩
  · intro s _ d
    exact ⟨fun h => .inl ⟨rfl,h⟩,fun h =>
      (h.resolve_right fun ⟨t,_,e,_⟩ => l.succ_ne_zero t e).2⟩
  intro t a b lt e order upper
  have sb := l.trans upper fit.ksmall
  have sa := l.trans order sb
  have sd : R.le (middle R a b) (R.len (P x).z) :=
    l.trans (halves H order (k := b) (l.trans (le_add H b R.one)
      (by rw [l.add_comm a (R.succ b)]; exact le_add H _ _))).2.1 sb
  have leftLaw := countLaw H hx hd fit fill lt e sa sb false
  have rightLaw := countLaw H hx hd fit fill lt e sa sb true
  refine ⟨leftLaw,rightLaw,?_⟩
  intro c hc
  have mm := l.refl (P x).m
  rcases fill.update H fit.pad lt e sa sb sd with ⟨yes,end'⟩|⟨no,end'⟩
  · obtain ⟨c',_,load,large⟩ := yes
    have same := leftLaw.unique mm hc ((count_iff H e sa sb).mpr load)
    exact .inl ⟨same.symm ▸ large,end',agrees H e lt (.inl
      ⟨⟨c',l.trans (leftLaw.bound mm ((count_iff H e sa sb).mpr load)) fit.small,load,large⟩,rfl⟩)⟩
  · refine .inr ⟨Classical.byContradiction ?_,end',agrees H e lt (.inr ⟨no,rfl⟩)⟩
    intro large
    exact no ⟨c,l.trans (leftLaw.bound mm hc) fit.small,(count_iff H e sa sb).mp hc,large⟩

theorem refute (hx : Γ.sat σ x) (hd : Def R Γ P)
    (fit : Fits H (P x)) (fill : (P x).Filled w)
    (few : ¬R.le (P x).m (P x).k) (func : Interval R (P x).map (P x).m (P x).k) :
    ¬Injective R (P x).map (P x).m := by
  have hw := Num.last R Γ
  have h := hd.lift Γ.ext
  exact Trace.impossible H (Ctx.assign hx w)
    (J := fun y : Γ.push.X => (P y.1).map)
    (E := fun y : Γ.push.X => (P y.1).ends y.2)
    (C := fun y : Γ.push.X => (P y.1).current y.2)
    (L := fun y : Γ.push.X => (P y.1).counts false y.2)
    (U := fun y : Γ.push.X => (P y.1).counts true y.2)
    h.z h.m h.k h.map (h.ends hw) (h.current hw) (h.counts hw false) (h.counts hw true)
    fit.small few func (execute H hx hd fit fill)

end SIT.Sharp.Split.Plan
