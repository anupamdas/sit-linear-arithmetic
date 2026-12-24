import Bound.Payload
import SIT.UniformFunctional

/-! # An explicit Σ₁ graph of literal boxing in functional arithmetic

Translate the project's bounded diagonal certificate to the functional
language. The only other conditions are bounded arithmetic checks on
the guessed numeral registers and a fixed polynomial recombination.
-/
namespace SIT.Parikh.BoxGraph
open Header Words Functional UniformB.Inline Semantics
open FragBuss (standard)
open DSL (Tm B)

def literal : Tm → Term
  | .var i => .var i
  | .lit n => num n
  | .add s t => .add (literal s) (literal t)
  | .mul s t => .mul (literal s) (literal t)

def translate : B → Formula
  | .eq s t => .eq (literal s) (literal t)
  | .le s t => .le (literal s) (literal t)
  | .neg a => .neg (translate a)
  | .imp a b => .imp (translate a) (translate b)
  | .conj a b => .neg (.imp (translate a) (.neg (translate b)))
  | .all i j a => if i = j then .neg (.eq .zero .zero) else .ball i (.var j) (translate a)
  | .ex i j a => if i = j then .neg (.eq .zero .zero) else .bex i (.var j) (translate a)

theorem bounded (a : B) : (translate a).bounded = true := by
  induction a with
  | eq | le => rfl
  | neg a h => exact h
  | imp a b h k | conj a b h k => simp [translate,Formula.bounded,h,k]
  | all i j a h | ex i j a h =>
    by_cases q : i = j <;> simp [translate,q,Formula.bounded,h,Term.omits]

theorem numeral (σ : Val ℕ) (n : ℕ) : standard.toOps.eval σ (num n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem value (σ : Val ℕ) (a : Tm) : standard.toOps.eval σ (literal a) = a.eval σ := by
  induction a with
  | var => rfl
  | lit n => exact numeral σ n
  | add s t h g => exact congrArg₂ Nat.add h g
  | mul s t h g => exact congrArg₂ Nat.mul h g

theorem truth (σ : Val ℕ) (a : B) :
    standard.toOps.sat σ (translate a) ↔ a.eval σ := by
  induction a generalizing σ with
  | eq s t | le s t => simp only [translate,Ops.sat,value,B.eval] <;> rfl
  | neg a h => exact not_congr (h _)
  | imp a b h k => exact imp_congr (h _) (k _)
  | conj a b h k =>
    rw [translate,Ops.sat,Ops.sat,h,Ops.sat,k,B.eval]
    simp
  | all i j a h | ex i j a h =>
    by_cases e : i = j
    · simp [translate,e,Ops.sat,B.eval]
    · simp only [translate,e,if_false,Ops.sat,Ops.eval,set_other (Ne.symm e),h,B.eval,
        ne_eq,not_false_eq_true,true_and]
      rfl

/-- Slot 35 is the guessed radix shift of the numeral core. -/
def binary : B :=
  .conj (.le (.lit 1) (.var 35))
    (.all 36 35 (.all 37 35
      (.imp (.eq (.var 35) (.mul (.var 36) (.var 37)))
        (.imp (.neg (.eq (.var 36) (.lit 1)))
          (.ex 38 36 (.eq (.var 36) (.mul (.lit 2) (.var 38))))))))

theorem binary_sat (σ : Val ℕ) : binary.eval σ ↔ Binary (σ 35) := by
  simp [binary,B.eval,Tm.eval,Arithmetic.set,Binary,imp_iff_not_or]

def output : Tm :=
  .add (.lit fA) (.mul (.lit fB)
    (.add (.var 34) (.mul (.var 35) (.add (.lit fC) (.mul (.lit fD) (.var 4))))))

def assemble (s : Graph.Test) : Tm :=
  .add (.lit (raw front)) (.mul (.lit (scale front))
    (.add (.var 34) (.mul (.var 35) (.lit (pack (back s))))))

def body (s : Graph.Test) : B :=
  .conj (HeaderDSL.formula 8) (.conj binary
    (.conj (.neg (.le (.var 35) (.var 34)))
      (.conj (.eq (.var 8) output) (.eq (.var 2) (assemble s)))))

theorem body_sat (s : Graph.Test) (σ : Val ℕ) :
    standard.toOps.sat σ (translate (body s)) ↔
      Cert (σ 4) (σ 8) (σ 6) ∧ Binary (σ 35) ∧ σ 34 < σ 35 ∧
        σ 8 = F (σ 4) (σ 34) (σ 35) ∧ σ 2 = join s (σ 34) (σ 35) := by
  simp only [truth,body,B.eval,HeaderDSL.eval 8 (Or.inr rfl),binary_sat,Tm.eval,Nat.not_le]
  rfl

/-- Inputs occupy 4 and 2. Slots 6,8,34,35 are respectively a table
bound, diagonal output, raw core and its radix shift. -/
def graph (s : Graph.Test) : Formula :=
  .ex 6 (.ex 8 (.ex 34 (.ex 35 (translate (body s)))))

theorem sigma (s : Graph.Test) : SigmaH (graph s) :=
  .existsVar _ (.existsVar _ (.existsVar _ (.existsVar _ (.matrix (bounded _)))))

theorem standard_graph (s : Graph.Test) (a b : ℕ) :
    standard.toOps.sat (slots 4 a b) (graph s) ↔ b = code (boxed s a) := by
  simp only [graph,Ops.sat,body_sat]
  exact specification s a b

theorem literal_graph (s : Graph.Test) (A : Fm) (b : ℕ) :
    standard.toOps.sat (slots 4 (code A) b) (graph s) ↔ b = code (Blocks.B s A) :=
  standard_graph s _ _

theorem literal_MSP (s : Graph.Test) (A : Fm) (b : ℕ) :
    reads standard (raise (graph s)) 4 (code A) b ↔ b = code (Blocks.B s A) :=
  (raise_sat _ _ _).trans (literal_graph s A b)

end SIT.Parikh.BoxGraph
