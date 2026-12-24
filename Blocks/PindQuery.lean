import Blocks.Schemes
import Blocks.PindStream
import SIT.SharpSyntax

/-!
# The literal PIND diagram in the ordinary axiom query
-/

namespace Blocks.Parser
open SIT SIT.Words SIT.Combine SIT.FragCheck SIT.ModelSchema
open SIT.FragCheck.Pattern (runNum)
open SIT.ModelSchema.Expr

theorem emit (d : Tok) (l : List Tok) : digit d + 16 * pack l = pack (d :: l) := rfl

theorem pind_code (σ : Nat → Nat) (A : Fm) :
    (polynomial (.arg 0)).num (extend σ (code A)) = code (pind A) := by
  simp only [polynomial,pind,impC,allC,eqC,conjC,negC,zeroC,Expr.num,extend,
    Form.conj,Form.eq,code,word,atomWord,emit,concat_pack]

theorem pind_le (A : Fm) : code A ≤ code (pind A) := by
  have h : (word A).length < (word (pind A)).length := by
    simp only [pind,word,List.length_cons,List.length_append]
    omega
  apply Nat.le_trans (Nat.le_of_lt (pack_bounds _).2)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide)
    (by omega : 4 * (word A).length + 1 ≤ 4 * (word (pind A)).length))
    (pack_bounds _).1

theorem polynomial_iff (σ : Nat → Nat) (n : Nat) :
    runNum Sharp.T0 n σ (inductionCase .pind) ↔ ∃ a, code a = n ∧ PindAx a := by
  change (∃ i ≤ n, Num.MatrixCode sharp i ∧
     (polynomial (.arg 0)).num (extend σ i) = n) ↔ _
  constructor
  · rintro ⟨i,_,⟨a,rfl,h,w,j⟩,e⟩
    rw [pind_code] at e
    exact ⟨_,e,_,h,w,j,rfl⟩
  · rintro ⟨b,rfl,a,h,w,j,rfl⟩
    exact ⟨_,pind_le a,⟨a,rfl,h,w,j⟩,pind_code σ a⟩

open SIT.Schema (eqReflCase eqSymmCase eqTransCase denCase ax12Case bdCase)

def rest (n : Nat) (P : Prop) : Prop :=
  Schema.propositional n ∨ Schema.quantifier n ∨
  (Schema.eqReflCase n ∨ Schema.eqSymmCase n ∨ Schema.eqTransCase n ∨ Schema.denCase n ∨
   Schema.ax12Case n ∨ Schema.bdCase n ∨ P) ∨
  Schema.congruence n ∨ Schema.vacuity n ∨ Num.baseCase base n

set_option maxHeartbeats 1300000 in
theorem run_decomp (σ : Nat → Nat) (n : Nat) :
    runNum Sharp.T0 n σ (queries .pind) =
    rest n (runNum Sharp.T0 n σ (inductionCase .pind)) := rfl

theorem ordinary_iff (σ : Nat → Nat) (n : Nat) :
    runNum Sharp.T0 n σ (queries .pind) ↔ ∃ a, code a = n ∧ S.ax a := by
  have e : ¬ Num.indCase noInd n := by
    rintro ⟨_,_,⟨_,_,x,_⟩,_⟩; contradiction
  have e' : rest n (Num.indCase noInd n) ↔ Num.AxCode noInd base n :=
    (Num.unroll_iff _).symm
  have split (P : Prop) : rest n P ↔ rest n (Num.indCase noInd n) ∨ P := by
    simp only [rest,e,or_false]
    apply Iff.of_eq
    ac_rfl
  rw [run_decomp,split,e',polynomial_iff]
  exact ⟨by rintro (⟨a,u,v⟩|⟨a,u,v⟩); exact ⟨a,u,.inl v⟩; exact ⟨a,u,.inr v⟩,
    by rintro ⟨a,u,v|v⟩; exact .inl ⟨a,u,v⟩; exact .inr ⟨a,u,v⟩⟩

end Blocks.Parser

