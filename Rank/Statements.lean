import Rank.Paid

/-!
# Costed propositional and distribution axioms on model formulas
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {D : Job m}


/-- The carrier for a finite number of ordinary Hilbert steps. -/
structure Stmt {m : Engine} [Engine.Wide m] (D : Job m) where
  val : T m
  ok : D.Fine val

namespace Stmt
variable {A B C : Stmt D} {x : T m}
open Sharp (hasWords)
open Sharp.Recast (logical logic)

def imp (A B : Stmt D) : Stmt D := ⟨im A.val B.val,A.ok.imp B.ok⟩
def andIff (A B : Stmt D) : Stmt D := ⟨bi A.val B.val,A.ok.bi B.ok⟩
def neg (A : Stmt D) : Stmt D := ⟨ng A.val,A.ok.neg⟩
def all (h : D.Name x) (A : Stmt D) : Stmt D := ⟨al x A.val,A.ok.all h⟩

def Pr (A : Stmt D) := D.Paid A.val
theorem ax (A : Stmt D) (h : (lab m).ax A.val) : Pr A := Job.Paid.ax A.ok h
theorem mp (h : Pr (A.imp B)) (a : Pr A) : Pr B :=
  Job.Paid.mp h a B.ok
theorem gen (t : D.Name x) (a : Pr A) : Pr (all t A) :=
  Job.Paid.gen a t

theorem k (A B : Stmt D) : Pr (A.imp (B.imp A)) :=
  ax _ (logical ((logic (W0 m)).ax_k hasWords A.ok.1 B.ok.1))
theorem s (A B C : Stmt D) :
    Pr ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))) :=
  ax _ (logical ((logic (W0 m)).ax_s hasWords A.ok.1 B.ok.1 C.ok.1))
theorem cl (A B : Stmt D) : Pr ((A.neg.imp B.neg).imp (B.imp A)) :=
  ax _ (logical ((logic (W0 m)).ax_cl hasWords A.ok.1 B.ok.1))
theorem iL (A B : Stmt D) : Pr ((A.andIff B).imp (A.imp B)) :=
  ax _ (logical ((logic (W0 m)).ax_iL hasWords A.ok.1 B.ok.1))
theorem iR (A B : Stmt D) : Pr ((A.andIff B).imp (B.imp A)) :=
  ax _ (logical ((logic (W0 m)).ax_iR hasWords A.ok.1 B.ok.1))
theorem iI (A B : Stmt D) : Pr ((A.imp B).imp ((B.imp A).imp (A.andIff B))) :=
  ax _ (logical ((logic (W0 m)).ax_iI hasWords A.ok.1 B.ok.1))
theorem dist (t : D.Name x) (A B : Stmt D) :
    Pr ((all t (A.imp B)).imp ((all t A).imp (all t B))) :=
  ax _ (logical ((logic (W0 m)).ax_dist hasWords t.1 A.ok.1 B.ok.1))

end Stmt

end
end Rank.Warp

