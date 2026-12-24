import SIT.SharpQueueSearch
import SIT.SharpQueueGen

/-!
# Sorted literal tape with no stored addresses

Each valid key occurs once. The strict precedence property is stated at
the start of the later record so that all earlier entries are available
when the very first bit of its description is requested.
-/
namespace SIT.Sharp.Queue
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D}

structure Sorted (R : Ops D) (z sep n : D) (K : Test D) (L : Letters D) (W : Test D) : Prop where
  covers : ∀ {i a}, K i a → Done R z sep L W (R.succ n) i a
  valid : ∀ s, ¬R.le (R.succ n) s → W s sep →
    ∃ i a p, K i a ∧ Record R z sep L W i a p s
  first : ∀ {i a p s}, ¬R.le (R.succ n) s → K i a → Record R z sep L W i a p s →
    First R z sep K L W s i a

section
variable {z sep n p s q t i a j b : D} {K W : Test D} {L : Letters D}
  (H : R.Models 0) (S : Sorted R z sep n K L W)
include H S

theorem Sorted.unique (hi : K i a) (hs : ¬R.le (R.succ n) s) (ht : ¬R.le (R.succ n) t)
    (h : Record R z sep L W i a p s) (g : Record R z sep L W i a q t) :
    p=q ∧ s=t := by
  obtain ⟨v,vz,u,uz,lu,r⟩ := S.covers hi
  have pinned {x y} (ly : ¬R.le (R.succ n) y) (l : Record R z sep L W i a x y)
      (bd : R.le y (R.len z)) : y=u :=
    H.discrete.antisymm
      (Classical.byContradiction (fun bad => (S.first ly hi l).1.2 ⟨v,vz,u,uz,bad,r⟩))
      (Classical.byContradiction (fun bad => (S.first lu hi r).1.2
        ⟨x,H.discrete.trans l.1.1 bd,y,bd,bad,l⟩))
  have eq {x y} (ly : ¬R.le (R.succ n) y) (l : Record R z sep L W i a x y) : y=u := by
    have le : R.le y u := Classical.byContradiction
      (fun bad => (S.first ly hi l).1.2 ⟨v,vz,u,uz,bad,r⟩)
    exact pinned ly l (H.discrete.trans le uz)
  have e := (eq hs h).trans (eq ht g).symm
  subst t
  exact ⟨h.1.unique H g.1,rfl⟩

theorem Sorted.precedes (src : Source R z sep n K L) (hs : ¬R.le (R.succ n) s)
    (h : K i a) (v : Record R z sep L W i a p s) (hj : K j b)
    (lt : ¬R.le a b ∨ (a=b ∧ ¬R.le i j)) : Done R z sep L W p j b := by
  apply Classical.byContradiction
  intro bad
  have pend : Pending R z sep K L W s j b :=
    ⟨hj,fun w => bad ((Done.stable H v.1.1 v.1.2.2).mp w)⟩
  obtain ⟨le,eq⟩ := (S.first hs h v).2 j (src.small hj).1 b (src.small hj).2 pend
  exact lt.elim (fun k => k le) (fun u => u.2 (eq u.1.symm))

end

variable {Γ : Ctx D} {x : Γ.X} {σ : Val D}
  {z sep n u : Fn Γ} {K : Γ.X → Test D} {L : Γ.X → Letters D}

theorem schedule (H : R.Models 0) (hx : Γ.sat σ x)
    (hz : Num R Γ z) (hsep : Num R Γ sep) (hn : Num R Γ n) (hu : Num R Γ u)
    (hK : RuleDef R Γ K) (hL : TransDef R Γ L)
    (src : Source R (z x) (sep x) (n x) (K x) (L x))
    (small : R.le (R.succ (n x)) (R.len (z x))) {a : D}
    (cap : R.le (R.mul (R.succ (n x)) (R.len (u x))) (R.len a))
    (ne : sep x ≠ R.zero) (sepSize : R.le (sep x) (R.len (z x)))
    (sepFits : R.le (R.len (sep x)) (R.len (u x)))
    (letters : ∀ {i a j d}, K x i a → ¬R.le a j → L x i j d → R.le (R.len d) (R.len (u x))) :
    ∃ w, R.le (R.len w) (R.mul (R.succ (n x)) (R.len (u x))) ∧
      Sorted R (z x) (sep x) (n x) (K x) (L x) (Cell R (z x) (u x) (R.succ (n x)) w) := by
  obtain ⟨w,bound,tape⟩ := generate H hx hz hsep hn hu hK hL src small cap ne sepSize sepFits letters
  let W := fun y : Γ.push.X => Cell R (z y.1) (u y.1) (R.succ (n y.1)) y.2
  have hW : RuleDef R Γ.push W := by
    intro Δ r e i d hi hd
    exact Cell.definable (hz.lift (Γ.ext.comp e)) (hu.lift (Γ.ext.comp e))
      (hn.succ.lift (Γ.ext.comp e)) ((Num.last R Γ).lift e) hi hd
  have prog (s) (ls : ¬R.le (R.succ (n x)) s) :=
    progress (K := fun y : Γ.push.X => K y.1) (L := fun y : Γ.push.X => L y.1) H (Ctx.assign hx w) (hz.lift Γ.ext) (hsep.lift Γ.ext) (hn.lift Γ.ext)
      (hK.lift Γ.ext) (hL.lift Γ.ext) hW small src tape s ((H.discrete.total _ _).resolve_right ls)
  refine ⟨w,bound,?_,?_,?_⟩
  · intro i b h
    exact covers (K := fun y : Γ.push.X => K y.1) (L := fun y : Γ.push.X => L y.1) H (Ctx.assign hx w) (hz.lift Γ.ext) (hsep.lift Γ.ext) (hn.lift Γ.ext)
      (hK.lift Γ.ext) (hL.lift Γ.ext) hW small src tape h
  · intro s ls e
    obtain ⟨i,b,p,f,_,r⟩ := Progress.valid H src tape ls (prog s ls) e
    exact ⟨i,b,p,f.1.1,r⟩
  · exact fun {_ _ _ s} ls => Record.first H src tape ls (prog s ls)
end SIT.Sharp.Queue
