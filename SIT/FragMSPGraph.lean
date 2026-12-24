import SIT.FragBuss
import SIT.Marking

/-!
# The relational graph for most significant part

Slots 2 and 3 are the number and the shift. Slot 4 is the result.
The graph uses the jump in binary length from u to u + 1. When the
shift reaches the input length the result is zero. The graph then
needs no witness for a large power of two.
-/
namespace SIT.FragPresentation.MSP
open Semantics Form FragBuss
variable {D : Type} {L : Fm}

def size (L : Fm) (i j : Nat) : Fm :=
  ex 2 (conj (Form.eq 2 i) (ex 3 (conj (Form.eq 3 j) L)))

def large (L : Fm) : Fm :=
  conj (ex 7 (conj (size L 5 7) (.atom (.le 7 6)))) (.atom (.zero 4))

def small (L : Fm) : Fm :=
  ex 7 (ex 8 (conj (.atom (.succ 7 8))
    (conj (.atom (.le 8 5)) (conj (size L 7 6)
      (conj (ex 9 (conj (.atom (.succ 6 9)) (size L 8 9)))
        (conj (ex 9 (conj (.atom (.mul 4 8 9)) (.atom (.le 9 5))))
          (ex 9 (conj (.atom (.succ 4 9))
            (ex 10 (conj (.atom (.mul 9 8 10)) (neg (.atom (.le 10 5)))))))))))))

def matrix (L : Fm) : Fm :=
  ex 5 (conj (Form.eq 5 2) (ex 6 (conj (Form.eq 6 3) (imp (neg (large L)) (small L)))))

def graph (L : Fm) (a b x : Nat) : Fm :=
  all 3 (imp (Form.eq 3 b) (all 2 (imp (Form.eq 2 a)
    (all 4 (imp (Form.eq 4 x) (matrix L))))))

/-- Totality and single-valuedness of the same graph. -/
def laws (L : Fm) : Fm :=
  all 2 (all 3 (ex 4 (conj (matrix L)
    (all 5 (imp (all 4 (imp (Form.eq 4 5) (matrix L))) (Form.eq 4 5))))))

theorem wf (h : L.WF) : (matrix L).WF := by
  simp [matrix,large,small,size,Form.eq,ex,conj,WF,h]

theorem laws_wf (h : L.WF) : (laws L).WF := by
  simp [laws,ex,conj,Form.eq,WF,wf h]

theorem avoids (h : 1 ∉ L.vars) : 1 ∉ (matrix L).vars := by
  simp [matrix,large,small,size,Form.eq,ex,conj,vars,Atom.vars,h]

theorem height (L : Fm) : Marking.height (matrix L) ≤ Marking.height L + 48 := by
  simp only [matrix,large,small,size,Form.eq,ex,conj,Marking.height,Nat.zero_max,Nat.add_assoc,Nat.reduceAdd,← Nat.add_max_add_right,Nat.max_le]
  omega

theorem sat_matrix (B : Functional.Ops D) (P : D → D → Prop)
    (h : ∀ σ, B.graphs.sat σ L ↔ P (σ 2) (σ 3)) (σ : Val D) :
    B.graphs.sat σ (matrix L) ↔ Ops.ShiftGraph B P (σ 2) (σ 3) (σ 4) := by
  have s (i j : Nat) (hi : i ≠ 2) (hj : j ≠ 2) (hj₃ : j ≠ 3) (τ : Val D) :
      B.graphs.sat τ (size L i j) ↔ P (τ i) (τ j) := by
    simp [size,Str.sat_ex,Str.sat_conj,Str.sat,Str.atomic,Form.eq,h,hi,hj,hj₃]
  have o (τ : Val D) : B.graphs.sat τ (imp (neg (large L)) (small L)) ↔
      B.graphs.sat τ (large L) ∨ B.graphs.sat τ (small L) :=
    Classical.or_iff_not_imp_left.symm
  simp only [matrix,Str.sat_ex,Str.sat_conj,o]
  simp [large,small,Str.sat_ex,Str.sat_conj,Str.sat,Str.atomic,
    Form.eq,s,Semantics.set,Ops.ShiftGraph]
  simp [Functional.Ops.graphs]

theorem sat_laws (B : Functional.Ops D) (P : D → D → Prop)
    (h : ∀ σ, B.graphs.sat σ L ↔ P (σ 2) (σ 3)) (σ : Val D) :
    B.graphs.sat σ (laws L) ↔
      ∀ x y, ∃ q, Ops.ShiftGraph B P x y q ∧ ∀ r, Ops.ShiftGraph B P x y r → q = r := by
  simp [laws,Str.sat_ex,Str.sat_conj,Str.sat,Str.atomic,Form.eq,sat_matrix B P h,Semantics.set]

theorem sat_graph {R : Ops D} (h : R.Basic)
    (hl : ∀ σ, R.graphs.sat σ L ↔ R.len (σ 2) = σ 3)
    {a b x : Nat} (ha : a ≠ 3) (ha' : a ≠ 2) (hb : b ≠ 3)
    (hx : x ≠ 3) (hx' : x ≠ 2) (hx4 : x ≠ 4) (σ : Val D) :
    R.graphs.sat σ (graph L a b x) ↔ R.msp (σ a) (σ b) = σ x := by
  have m (τ : Val D) : R.graphs.sat τ (matrix L) ↔ R.msp (τ 2) (τ 3) = τ 4 :=
    (sat_matrix R.toOps (fun u v => R.len u = v) hl τ).trans (h.msp_iff _ _ _)
  simp [graph,Form.eq,Str.sat,Str.atomic,m,Semantics.set,ha,ha',hb,hx,hx',hx4]

end SIT.FragPresentation.MSP

/-- A common budget for the fixed cores of the length and MSP guards. -/
def SIT.Marking.guardHeight (L : SIT.Fm) := SIT.Marking.height L + 48
