import Rank.Choices

/-!
# Elementary actions on each kind of constructor
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {u v w f g a b c : A → T m} {i j k : A → m.X} {δ : Tok} {P Q : A → Prop}


open Classical
namespace Plan
variable (p : Plan m)

def act (f : T m → T m) (t : Frame m) : T m :=
  let a := t.a
  let b := t.b
  let c := t.c
  match t.tag with
  | .neg => p.unary (ng (f a))
  | .imp | .iff => p.pair t.tag (f a) (f b)
  | .all => p.unary (al (p.rename a) (f b))
  | .bd => p.unary (bd (p.rename a) (p.rename b) (f c))
  | .zero => ze (p.rename a)
  | .add | .mul => tok m t.tag ⋄ p.rename a ⋄ p.rename b ⋄ p.rename c
  | _ => tok m t.tag ⋄ p.rename a ⋄ p.rename b

theorem rename_elem (g : WD u) : WD (fun x => p.rename (u x)) := by
  have d := g.size.cutSub (Dfn.const 1)
  apply WD.var
  exact Dfn.split (d.le (.const _)) d (d.mul (.const _))

theorem pad_elem (h : m.Dfn i) (g : WD u) : WD (fun x => p.pad (i x) (u x)) := by
  have d := (h.add (Dfn.const 7)).add g.size
  have e := (((d.quot (.const p.r)).mul (.const p.r)).add (.const (2*p.r))).cutSub d
  exact (WD.fixed (tok m .imp)).cat (((WD.fixed (tok m .imp)).cat (((WD.fixed (tok m .zero)).cat (WD.var e)).cat (.fixed (refl0 m)))).cat g)

theorem unary_elem (h : WD u) : WD (fun x => p.unary (u x)) :=
  WD.split (band_elem (.const p.r) (.const p.C) h) h (p.pad_elem (.const 0) h)

theorem pair_elem (d : Tok) (g : WD u) (h : WD v) : WD (fun x => p.pair d (u x) (v x)) := by
  let t : WD (fun _ : A => tok m d) := WD.fixed _
  have l := t.cat (g.cat h)
  unfold pair
  exact WD.split (band_elem (.const p.r) (.const p.C) l) l
    (WD.split (band_elem (.const p.r) (.const p.C) g)
      (t.cat (g.cat (p.pad_elem (t.cat g).size h)))
      (t.cat ((p.pad_elem t.size g).cat (p.pad_elem (.const 0) h))))

theorem act_elem (d : Tok) (g : WD u) (h : WD v) (l : WD w) (r : m.Dfn i) (s : m.Dfn j) :
    WD (fun x => p.act (prior (i x) (j x)) ⟨d,u x,v x,w x⟩) := by
  have a := p.rename_elem g
  have b := p.rename_elem h
  have c := p.rename_elem l
  have s1 := prior_elem r s g
  have s2 := prior_elem r s h
  have s3 := prior_elem r s l
  cases d with
  | imp => exact p.pair_elem .imp s1 s2
  | iff => exact p.pair_elem .iff s1 s2
  | neg => exact p.unary_elem ((WD.fixed (tok m .neg)).cat s1)
  | all => exact p.unary_elem ((WD.fixed (tok m .all)).cat (a.cat s2))
  | bd => exact p.unary_elem ((WD.fixed (tok m .bd)).cat (a.cat (b.cat s3)))
  | zero => exact (WD.fixed (tok m .zero)).cat a
  | add => exact (WD.fixed (tok m .add)).cat (a.cat (b.cat c))
  | mul => exact (WD.fixed (tok m .mul)).cat (a.cat (b.cat c))
  | tick => exact (WD.fixed (tok m .tick)).cat (a.cat b)
  | v => exact (WD.fixed (tok m .v)).cat (a.cat b)
  | eq => exact (WD.fixed (tok m .eq)).cat (a.cat b)
  | succ => exact (WD.fixed (tok m .succ)).cat (a.cat b)
  | le => exact (WD.fixed (tok m .le)).cat (a.cat b)
  | sep => exact (WD.fixed (tok m .sep)).cat (a.cat b)

end Plan

end
end Rank.Warp

