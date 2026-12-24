import Equiv.Graph

namespace SIT.Presentation
open Functional Semantics Form FragPresentation
variable {D : Type} {R : Ops D} {σ : Val D} {k : Nat} {ρ : Nat → Nat}

def letTerm (ρ : Nat → Nat) (k : Nat) (t : Term) (a : Fm) : Fm :=
  existsBelow k (conj (graph ρ (k+1) k t) a)

theorem Good.letTerm {a : Fm} (h : Below k ρ) (t : Term) (g : Good a) :
    Good (SIT.Presentation.letTerm ρ k t a) :=
  Good.bex h.1 ((graph_good (h.mono (Nat.le_succ _)) h.1 _).meet g)

theorem let_sat (h : Below k ρ) (o : σ 3 = R.one) (t : Term)
    (u : Fits R (σ 2) (σ ∘ ρ) t) (b : Fm) :
    R.graphs.sat σ (letTerm ρ k t b) ↔
      R.graphs.sat (set σ k (R.eval (σ ∘ ρ) t)) b := by
  have e := h.1
  have r (v : D) := graph_sat (h.mono (Nat.le_succ _)) (Nat.lt_succ_self k)
    (σ := set σ k v) (R := R) (by rwa [set_other (by omega : 3 ≠ k)]) t
    (by rw [h.set_eq (Nat.le_refl k),set_other (by omega : 2 ≠ k)]; exact u)
  simp only [letTerm,below_sat R _ _ e, Str.sat_conj,r,h.set_eq (Nat.le_refl k),set_self]
  exact ⟨by rintro ⟨_,_,rfl,u⟩; exact u, fun a => ⟨_,u.bound,rfl,a⟩⟩

/-- Only applied to bounded formulas. Guards can have arbitrarily complex
addition and multiplication terms. -/
def matrix (ρ : Nat → Nat) (k : Nat) : Formula → Fm
  | .eq s t => letTerm ρ k s (letTerm ρ (k+1) t (.atom (.eq k (k+1))))
  | .le s t => letTerm ρ k s (letTerm ρ (k+1) t (.atom (.le k (k+1))))
  | .neg a => .neg (matrix ρ k a)
  | .imp a b => .imp (matrix ρ k a) (matrix ρ k b)
  | .iff a b => .iff (matrix ρ k a) (matrix ρ k b)
  | .all x a => .all k (matrix (set ρ x k) (k+1) a)
  | .ex x a => ex k (matrix (set ρ x k) (k+1) a)
  | .ball x t a => letTerm ρ k t (.bd (k+1) k (matrix (set ρ x (k+1)) (k+2) a))
  | .bex x t a => letTerm ρ k t (.neg (.bd (k+1) k (.neg (matrix (set ρ x (k+1)) (k+2) a))))

theorem matrix_good (h : Below k ρ) (a : Formula) (ba : a.bounded = true) :
    Good (matrix ρ k a) := by
  induction a generalizing k ρ with
  | all | ex => contradiction
  | eq s t | le s t =>
    have e := h.1
    refine Good.letTerm h s (Good.letTerm (h.mono (Nat.le_succ _)) t ?_)
    simp [Good,vars,Atom.vars,bounded]; omega
  | neg a ih => exact ih h ba
  | imp a b ih jh | iff a b ih jh =>
    rw [Formula.bounded,Bool.and_eq_true] at ba
    simp [Good,matrix,bounded,vars,(ih h ba.1).1,(ih h ba.1).2,(jh h ba.2).1,(jh h ba.2).2]
  | ball x t a ih | bex x t a ih =>
    rw [Formula.bounded,Bool.and_eq_true] at ba
    have e := h.1
    have r := ih ((h.mono (Nat.le_succ _)).extend x) ba.2
    apply Good.letTerm h t
    simp [Good,bounded,vars,r.1,r.2]; omega

theorem matrix_sat (h : Below k ρ) (o : σ 3 = R.one) (a : Formula)
    (ba : a.bounded = true) (u : Covers R (σ 2) (σ ∘ ρ) a) :
    R.graphs.sat σ (matrix ρ k a) ↔ R.sat (σ ∘ ρ) a := by
  induction a generalizing k ρ σ with
  | all | ex => contradiction
  | eq s t | le s t =>
    have e := h.1
    rw [matrix,let_sat h o s u.1,let_sat (R := R) (h.mono (Nat.le_succ _))
      (by rwa [set_other (by omega : 3 ≠ k)]) t
      (by rw [set_other (by omega : 2 ≠ k),h.set_eq (Nat.le_refl k)]; exact u.2)]
    simp only [h.set_eq (Nat.le_refl k),Str.sat,Str.atomic,set_self,set_other (by omega : k ≠ k+1)]
    rfl
  | neg a ih => exact not_congr (ih h o ba u)
  | imp a b ih jh | iff a b ih jh =>
    rw [Formula.bounded,Bool.and_eq_true] at ba
    simp only [matrix,Str.sat,Ops.sat,ih h o ba.1 u.1,jh h o ba.2 u.2]
  | ball x t a ih | bex x t a ih =>
    rw [Formula.bounded,Bool.and_eq_true] at ba
    have e := h.1
    let d := R.eval (σ ∘ ρ) t
    let τ := set σ k d
    have lo := h.mono (Nat.le_succ _)
    have Eq (v : D) (hv : R.le v d) :
        R.graphs.sat (set τ (k+1) v) (matrix (set ρ x (k+1)) (k+2) a) ↔
          R.sat (set (σ ∘ ρ) x v) a := by
      have es : set τ (k+1) v ∘ set ρ x (k+1) = set (σ ∘ ρ) x v := by
        rw [lo.updated,show τ ∘ ρ = σ ∘ ρ from h.set_eq (Nat.le_refl k) _ _]
      rw [ih (lo.extend x) (by unfold τ; rwa [set_other (by omega : 3 ≠ k+1),
        set_other (by omega : 3 ≠ k)]) ba.2 (by rw [es]
                                                unfold τ
                                                rw [set_other (by omega : 2 ≠ k+1),set_other (by omega : 2 ≠ k)]
                                                exact u.2 v hv),es]
    rw [matrix,let_sat h o t u.1]
    simp only [Str.sat,set_other (by omega : k ≠ k+1),set_self,Ops.sat,R.eval_set _ _ _ _ ba.1,
      Classical.not_forall,Classical.not_imp,Classical.not_not,exists_prop]
    first | exact forall_congr' (fun v => imp_congr_ctx Iff.rfl (fun hv => Eq v hv))
          | exact exists_congr (fun v => and_congr_right (fun hv => Eq v hv))

end SIT.Presentation
