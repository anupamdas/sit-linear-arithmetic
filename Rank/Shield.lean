import Rank.Transported

/-!
# Deriving and removing the padding antecedent from reflexivity
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


namespace Job
open Sharp (hasWords)
open Sharp.Recast (logical logic)

def Close (D : Job m) (i : m.X) := ∃ k : ℕ, Near D.r (k:m.X) i

theorem Close.small (D : Job m) (k : ℕ) : D.Close (k:m.X) := ⟨k,.small _ le_rfl⟩
theorem Close.zero (D : Job m) : D.Close 0 := by simpa using Close.small D 0

theorem Close.add (s : D.Close i) (t : D.Close j) : D.Close (i+j) := by
  obtain ⟨a,l⟩ := s
  obtain ⟨b,h⟩ := t
  exact ⟨a+b,by rw [Nat.cast_add]; exact l.add h⟩

theorem Cheap.close (g : D.Cheap x) : D.Close (size x) :=
  let ⟨k,t⟩ := g.2; ⟨k,t.1⟩

theorem pad_var (h : D.Close i) (u : D.Cheap x) : D.Name (var (D.p.slackIndex i x)) := by
  let n := i+7+size x
  let j := D.p.slackIndex i x
  have g : D.Close n := (h.add (by simpa using Close.small D 7)).add u.close
  obtain ⟨k,l⟩ := g
  have q : j ≤ 2*D.r := (space_bounds D.p.pos n).2.1
  have v : Mult D.r (j+n) := (space_bounds D.p.pos n).2.2
  have a : Near D.r (k:m.X) j := by simpa using (Near.exact v 0).minus l
  refine ⟨is_var _,?_,k+1,by rw [Nat.cast_add,Nat.cast_one]; exact .var a⟩
  rw [var_size]
  exact ⟨3,by rw [Nat.cast_ofNat]; change j+1 ≤ _; counting [D.scale,D.single]⟩

theorem paid_refl (D : Job m) : D.Paid (refl0 m) := by
  have g := D.name 0
  exact Paid.ax (g.eq g) (logical ((logic (W0 m)).ax_eqRefl hasWords g.1))

theorem paid_shield (t : D.Name x) : D.Paid (im (ze x) (refl0 m)) := by
  let A : Stmt D := ⟨refl0 m,D.paid_refl.fine⟩
  let B : Stmt D := ⟨ze x,t.zero⟩
  exact Stmt.weaken (A := A) D.paid_refl B

theorem unpad (h : D.Close i) (u : D.Fine x) : Same D (D.p.pad i x) x :=
  Same.wrap u (paid_shield (pad_var h u.2))

theorem unary (h : D.Fine x) : Same D (D.p.unary x) x := by
  rw [Plan.unary]
  split
  · exact Same.refl h
  exact unpad (.zero _) h

end Job

end
end Rank.Warp

