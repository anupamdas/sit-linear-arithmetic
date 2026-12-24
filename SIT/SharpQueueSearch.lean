import SIT.SharpQueueStep
import SIT.SharpQueueDef
import SIT.SharpPHP

/-! # Existence of each next key and non-reuse of its charge -/
namespace SIT.Sharp.Queue
open FragBuss FragDef Semantics

variable {D : Type} {R : Ops D} {Γ : Ctx D} {x : Γ.X} {σ : Val D}
  {z sep n : Fn Γ} {K W : Γ.X → Test D} {L : Γ.X → Letters D}
  (H : R.Models 0) (hx : Γ.sat σ x)
  (hz : Num R Γ z) (hsep : Num R Γ sep) (hn : Num R Γ n)
  (hK : RuleDef R Γ K) (hL : TransDef R Γ L) (hW : RuleDef R Γ W)
  (small : R.le (R.succ (n x)) (R.len (z x)))
  (src : Source R (z x) (sep x) (n x) (K x) (L x))
  (tape : Printed R (z x) (sep x) (R.succ (n x)) (K x) (L x) (W x))

include H hx hz hsep hK hL hW src

theorem nextKey {s i a : D} (f : Pending R (z x) (sep x) (K x) (L x) (W x) s i a) :
    ∃ j b, First R (z x) (sep x) (K x) (L x) (W x) s j b := by
  let F := fun y : Γ.push.X => fun k => ∃ j, R.le j (R.len (z y.1)) ∧
    Pending R (z y.1) (sep y.1) (K y.1) (L y.1) (W y.1) y.2 j k
  let e := Γ.ext.comp Γ.push.ext
  have d : Pred R Γ.push.push (fun y => F y.1 y.2) := by
    unfold F
    apply (hz.lift e).sharpEx
    intro Δ r g j hj
    have l := e.comp g
    exact Pending.defn (hz.lift l) (hsep.lift l) (hK.lift l) (hL.lift l) (hW.lift l)
      ((Num.last R Γ).lift (Γ.push.ext.comp g)) hj ((Num.last R Γ.push).lift g)
  have ⟨iz,az⟩ := src.small f.1
  obtain ⟨b,_,⟨v,vz,pv⟩,minb⟩ := least H (F := F) (Ctx.assign hx s) d az ⟨i,iz,f⟩
  let G := fun y : Γ.push.push.X => fun j =>
    Pending R (z y.1.1) (sep y.1.1) (K y.1.1) (L y.1.1) (W y.1.1) y.1.2 j y.2
  have g := e.comp Γ.push.push.ext
  have d' : Pred R Γ.push.push.push (fun y => G y.1 y.2) :=
    Pending.defn (hz.lift g) (hsep.lift g) (hK.lift g) (hL.lift g) (hW.lift g)
      ((Num.last R Γ).lift (Γ.push.ext.comp Γ.push.push.ext)) (Num.last R Γ.push.push)
      ((Num.last R Γ.push).lift Γ.push.push.ext)
  obtain ⟨j,_,pj,minj⟩ := least H (F := G) (Ctx.assign (Ctx.assign hx s) b) d' vz pv
  refine ⟨j,b,pj,?_⟩
  intro k kz l _ pk
  refine ⟨Classical.byContradiction fun h => minb l h ⟨k,kz,pk⟩,?_⟩
  rintro rfl
  exact Classical.byContradiction fun h => minj k h pk

include hn small tape in
theorem progress (s : D) (hs : R.le s (R.succ (n x))) :
    Progress R (z x) (sep x) (K x) (L x) (W x) s := by
  let P := fun y : Γ.X => fun j => R.le j (R.succ (n y)) →
    Progress R (z y) (sep y) (K y) (L y) (W y) j
  have d : Pred R Γ.push (fun y => P y.1 y.2) :=
    ((Num.last R Γ).leS (hn.succ.lift Γ.ext)).imp
      (Progress.defn (hz.lift Γ.ext) (hsep.lift Γ.ext) (hK.lift Γ.ext)
        (hL.lift Γ.ext) (hW.lift Γ.ext) (Num.last R Γ))
  refine induct H (F := P) hx d (fun _ => Progress.start H _ _ _ _ _) ?_ s hs
  intro j ih ls
  exact Progress.step H src tape small (succ_not_le H ls)
    (ih (H.discrete.trans (le_add H _ _) ls))

section
omit hz hK hL src
theorem boundary {s t q : D} (le : R.le s q) (lt : ¬R.le t q)
    (qz : R.le q (R.len (z x))) (e : W x q (sep x)) :
    ∃ j, R.le j (R.len (z x)) ∧ R.le s j ∧ ¬R.le t j ∧ W x j (sep x) ∧
      ∀ p, R.le p (R.len (z x)) → R.le s p → ¬R.le j p → ¬ W x p (sep x) := by
  let F := fun y : Γ.push.X => fun j => R.le y.2 j ∧ W y.1 j (sep y.1)
  have d : Pred R Γ.push.push (fun y => F y.1 y.2) :=
    (((Num.last R Γ).lift Γ.push.ext).leS (Num.last R Γ.push)).and
      (hW (Γ.ext.comp Γ.push.ext) (Num.last R Γ.push) (hsep.lift (Γ.ext.comp Γ.push.ext)))
  obtain ⟨j,jq,⟨sj,w⟩,first⟩ := least H (F := F) (Ctx.assign hx s) d qz ⟨le,e⟩
  exact ⟨j,H.discrete.trans jq qz,sj,fun u => lt (H.discrete.trans u jq),w,
    fun p _ v u f => first p u ⟨v,f⟩⟩
end

include hn small tape

theorem same_visit {s t i a k : D} (st : R.le s t) (lt : ¬R.le (R.succ (n x)) t)
    (f : Visit R (z x) (sep x) (K x) (L x) (W x) s i a k)
    (g : Visit R (z x) (sep x) (K x) (L x) (W x) t i a k) : s=t := by
  have gap (q) (qz : R.le q (R.len (z x))) (l : R.le s q) (u : ¬R.le t q) :
      ¬ W x q (sep x) := by
    intro w
    obtain ⟨j,jz,sj,jt,jw,no⟩ := boundary H hx hsep hW l u qz w
    have fi := (First.stable H sj no).mpr f.1
    have lm : ¬R.le (R.succ (n x)) j :=
      fun h => lt (H.discrete.trans h ((H.discrete.total _ _).resolve_right jt))
    obtain ⟨p,pz,r⟩ := Progress.close H src tape lm
      (progress H hx hz hsep hn hK hL hW small src tape _ ((H.discrete.total _ _).resolve_right lm)) fi jw
    exact g.1.1.2 ⟨p,pz,j,jz,jt,r⟩
  obtain ⟨p,_,u⟩ := f.2
  obtain ⟨q,_,v⟩ := g.2
  have b : Start R (z x) (sep x) (W x) t p := by
    refine ⟨H.discrete.trans u.1.1 st,u.1.2.1,?_⟩
    intro j jz pj jt
    by_cases ge : R.le s j
    · exact gap _ jz ge jt
    · exact u.1.2.2 _ jz pj ge
  exact u.2.symm.trans ((congrArg (fun r => R.add r k) (b.unique H v.1)).trans v.2)

theorem injection :
    Split.Injective R (Charge R (z x) (sep x) (K x) (L x) (W x)) (R.succ (n x)) := by
  rintro s t y ls lt ⟨i,_,a,_,k,_,f,u,e⟩ ⟨j,_,b,_,d,_,g,v,l⟩
  obtain ⟨rfl,rfl,rfl⟩ := src.disjoint f.1.1.1 g.1.1.1 u v (e.trans l.symm)
  rcases H.discrete.total s t with le|le
  · exact same_visit H hx hz hsep hn hK hL hW small src tape le lt f g
  · exact (same_visit H hx hz hsep hn hK hL hW small src tape le ls g f).symm

/-- The reserved last cell rules out any unprinted key, including when
the current record would still be partially written at the cutoff. -/
theorem covers {i a : D} (h : K x i a) :
    Done R (z x) (sep x) (L x) (W x) (R.succ (n x)) i a := by
  apply Classical.byContradiction
  intro bad
  let J := fun y : Γ.X => Charge R (z y) (sep y) (K y) (L y) (W y)
  have dj : RuleDef R Γ J :=
    fun {_ _} e {_ _} hs hy => Charge.defn (hz.lift e) (hsep.lift e) (hK.lift e)
      (hL.lift e) (hW.lift e) hs hy
  apply php H (J := J) hx dj small (H.discrete.succ_gt _)
    _ (injection H hx hz hsep hn hK hL hW small src tape)
  constructor
  · intro s ls
    have le := (H.discrete.total _ _).resolve_right ls
    obtain ⟨j,b,f⟩ := nextKey H hx hz hsep hK hL hW src (s:=s) (i:=i) (a:=a)
      ⟨h,fun u => bad (u.mono H le)⟩
    have ⟨jz,bz⟩ := src.small f.1.1
    obtain ⟨p,pz,k,kz,c,ka,_⟩ :=
      progress H hx hz hsep hn hK hL hW small src tape s le j jz b bz f
    exact ⟨_,src.room f.1.1 ka,j,jz,b,bz,k,kz,⟨f,p,pz,c⟩,ka,rfl⟩
  · rintro s y y' _ _ _ ⟨i,_,a,_,k,_,f,_,rfl⟩ ⟨j,_,b,_,d,_,g,_,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := f.unique H src g
    rfl
end SIT.Sharp.Queue
