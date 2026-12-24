import Rank.Solve

/-!
# Unique immediate constructor frames without recursion on model elements
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


open Sharp.Grammar

inductive SortOf where
  | name | form | skip

def SortOf.fits (s : SortOf) (w : T m) := match s with
  | .name => w.isName
  | .form => Formed w
  | .skip => w=nil m

theorem SortOf.prefix {s : SortOf} (h : s.fits x) (g : s.fits y)
    (e : x ⋄ u = y ⋄ v) : x=y ∧ u=v := by
  cases s with
  | name => exact FragWord.Word.name_prefix (W0 m).ind h g e
  | form => exact Tallies.form.prefix (T := tallies) h g e
  | skip =>
    change x = nil m at h
    change y = nil m at g
    rw [h,g] at e
    exact ⟨h.trans g.symm,FragWord.Word.left_cancel (W0 m).ind e⟩

structure Frame (m : Engine) [Engine.Wide m] where
  tag : Tok
  a : T m
  b : T m
  c : T m

namespace Frame
def fst : Tok → SortOf
  | .neg | .imp | .iff => .form
  | _ => .name
def snd : Tok → SortOf
  | .imp | .iff | .all => .form
  | .zero | .neg => .skip
  | _ => .name
def thd : Tok → SortOf
  | .add | .mul => .name
  | .bd => .form
  | _ => .skip

def Valid (u : Frame m) := u.tag ∈ formTags ∧
  (fst u.tag).fits u.a ∧ (snd u.tag).fits u.b ∧ (thd u.tag).fits u.c

def print (u : Frame m) := tok m u.tag ⋄ u.a ⋄ u.b ⋄ u.c

theorem unique {f g : Frame m} (a : f.Valid) (b : g.Valid)
    (e : f.print=g.print) : f=g := by
  rcases f with ⟨t,x,y,z⟩
  rcases g with ⟨d,u,v,w⟩
  change tok m t ⋄ x ⋄ y ⋄ z = tok m d ⋄ u ⋄ v ⋄ w at e
  have td : d=t := by
    by_contra no
    exact Sharp.Syntax.different (m := W0 m) (a := x ⋄ y ⋄ z) no ⟨_,e⟩
  subst d
  have t0 : x ⋄ y ⋄ z = u ⋄ v ⋄ w := FragWord.Word.left_cancel (W0 m).ind e
  obtain ⟨rfl,s⟩ := SortOf.prefix a.2.1 b.2.1 t0
  obtain ⟨rfl,rfl⟩ := SortOf.prefix a.2.2.1 b.2.2.1 s
  rfl

theorem parts (f : Frame m) :
    size f.a < size f.print ∧ size f.b < size f.print ∧ size f.c < size f.print := by
  rw [print,cat,st,cat,cat]
  exact ⟨by counting [nn (size f.b),nn (size f.c)], by counting [nn (size f.a),nn (size f.c)],
    by counting [nn (size f.a),nn (size f.b)]⟩

theorem pr1 (d : Tok) (x : T m) :
    (Frame.mk d x (nil m) (nil m)).print = tok m d ⋄ x := by
  simp only [print,nil,empty,Sharp.rightId]
theorem pr2 (d : Tok) (x y : T m) :
    (Frame.mk d x y (nil m)).print = tok m d ⋄ x ⋄ y := by
  simp only [print,nil,empty,Sharp.rightId]

end Frame


end
end Rank.Warp

