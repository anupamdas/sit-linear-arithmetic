import Bound.Unary

/-! # The single relational formula expressing total replay -/
namespace SIT.Parikh
open Semantics Form Graph FragModal
noncomputable section

/-- Inputs p,a occupy 3,2. Outputs b,q occupy 4,3 (reusing p).
The graph G receives a,b in 2,4. The final universal is equality-mediated
replacement of the proof checker's conclusion argument. -/
def totalSentence (t : Test) (G : Fm) : Fm :=
  all 3 (all 2 (imp t.check
    (ex 4 (ex 3 (conj G (all 2 (imp (eq 2 4) t.check)))))))

variable {D : Type}

/-- An arbitrary graph represented at slots 2,4. -/
def AtGraph (M : Str D) (G : Fm) (g : D → D → Prop) :=
  ∀ σ, M.sat σ G ↔ g (σ 2) (σ 4)

theorem sat_total (M : Str D) (t : Test) (G : Fm) {g : D → D → Prop}
    (h : AtGraph M G g) (σ : Val D) :
    M.sat σ (totalSentence t G) ↔
      ∀ p a, TestAt t M p a → ∃ b q, g a b ∧ TestAt t M q b := by
  unfold AtGraph at h
  simp only [totalSentence,Str.sat,Str.sat_ex,Str.sat_conj,h,eq,Str.atomic,
    sat_test,set_self,set_other (by decide : 2 ≠ 3),set_other (by decide : 3 ≠ 2),
    set_other (by decide : 4 ≠ 2),set_other (by decide : 2 ≠ 4),set_other (by decide : 4 ≠ 3)]
  simp

end
end SIT.Parikh
