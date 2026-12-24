import SIT.ModelPatterns

/-!
# Ordinary Hilbert schemes on arbitrary internal words

Each binder ranges over words with code at most that of the candidate.
Parameters have de Bruijn indices, with 0 denoting the last parameter.
Repeated arguments always evaluate to the identical word. The equality
with `Schema.unroll` checks all the displayed patterns and side conditions
against the numerical ordinary checker.
-/

namespace SIT.ModelSchema
open Param Semantics Words

namespace Expr

def eqC (a b : Expr) : Expr := .tag .eq (.cat a b)
def zeroC (a : Expr) : Expr := .tag .zero a
def succC (a b : Expr) : Expr := .tag .succ (.cat a b)
def addC (a b c : Expr) : Expr := .tag .add (.cat (.cat a b) c)
def mulC (a b c : Expr) : Expr := .tag .mul (.cat (.cat a b) c)
def leC (a b : Expr) : Expr := .tag .le (.cat a b)
def impC (a b : Expr) : Expr := .tag .imp (.cat a b)
def negC (a : Expr) : Expr := .tag .neg a
def iffC (a b : Expr) : Expr := .tag .iff (.cat a b)
def allC (a b : Expr) : Expr := .tag .all (.cat a b)
def bdC (a b c : Expr) : Expr := .tag .bd (.cat (.cat a b) c)

def exC (x a : Expr) := negC (allC x (negC a))
def conjC (a b : Expr) := negC (impC a (negC b))
def indC (a : Expr) :=
  let x := lit (varWord 0)
  let y := lit (varWord 1)
  impC (conjC (allC x (impC (zeroC x) a))
    (allC y (impC (allC x (impC (eqC x y) a))
      (allC x (impC (succC y x) a))))) (allC x a)

end Expr

open Expr

def kCase : Query :=
  .bind .form (.bind .form
    (.matchWord (impC (.arg 1) (impC (.arg 0) (.arg 1)))))

def sCase : Query :=
  .bind .form (.bind .form (.bind .form
    (.matchWord (impC (impC (.arg 2) (impC (.arg 1) (.arg 0))) (impC (impC (.arg 2) (.arg 1)) (impC (.arg 2) (.arg 0)))))))

def clCase : Query :=
  .bind .form (.bind .form
    (.matchWord (impC (impC (negC (.arg 1)) (negC (.arg 0))) (impC (.arg 0) (.arg 1)))))

def iLCase : Query :=
  .bind .form (.bind .form
    (.matchWord (impC (iffC (.arg 1) (.arg 0)) (impC (.arg 1) (.arg 0)))))

def iRCase : Query :=
  .bind .form (.bind .form
    (.matchWord (impC (iffC (.arg 1) (.arg 0)) (impC (.arg 0) (.arg 1)))))

def iICase : Query :=
  .bind .form (.bind .form
    (.matchWord (impC (impC (.arg 1) (.arg 0)) (impC (impC (.arg 0) (.arg 1)) (iffC (.arg 1) (.arg 0))))))

def propositional : Query :=
  .either kCase
  (.either sCase
  (.either clCase
  (.either iLCase
  (.either iRCase iICase))))

def distCase : Query :=
  .bind .name (.bind .form (.bind .form
    (.matchWord (impC (allC (.arg 2) (impC (.arg 1) (.arg 0))) (impC (allC (.arg 2) (.arg 1)) (allC (.arg 2) (.arg 0)))))))

def tCase : Query :=
  .bind .name (.bind .form
    (.matchWord (impC (allC (.arg 1) (.arg 0)) (.arg 0))))

def fourCase : Query :=
  .bind .name (.bind .form
    (.matchWord (impC (allC (.arg 1) (.arg 0)) (allC (.arg 1) (allC (.arg 1) (.arg 0))))))

def commCase : Query :=
  .bind .name (.bind .name (.bind .form
    (.matchWord (impC (allC (.arg 2) (allC (.arg 1) (.arg 0))) (allC (.arg 1) (allC (.arg 2) (.arg 0)))))))

def fiveCase : Query :=
  .bind .name (.bind .form
    (.matchWord (impC (negC (allC (.arg 1) (.arg 0))) (allC (.arg 1) (negC (allC (.arg 1) (.arg 0)))))))

def quantifier : Query :=
  .either distCase
  (.either tCase
  (.either fourCase
  (.either commCase fiveCase)))

def eqReflCase : Query :=
  .bind .name
    (.matchWord (eqC (.arg 0) (.arg 0)))

def eqSymmCase : Query :=
  .bind .name (.bind .name
    (.matchWord (impC (eqC (.arg 1) (.arg 0)) (eqC (.arg 0) (.arg 1)))))

def eqTransCase : Query :=
  .bind .name (.bind .name (.bind .name
    (.matchWord (impC (eqC (.arg 2) (.arg 1)) (impC (eqC (.arg 1) (.arg 0)) (eqC (.arg 2) (.arg 0)))))))

def denCase : Query :=
  .bind .name (.bind .name
    (.both (.different 1 0)
    (.matchWord (exC (.arg 1) (eqC (.arg 1) (.arg 0))))))

def ax12Case : Query :=
  .bind .name (.bind .name (.bind .form
    (.matchWord (impC (eqC (.arg 2) (.arg 1)) (impC (allC (.arg 1) (.arg 0)) (allC (.arg 2) (impC (eqC (.arg 2) (.arg 1)) (.arg 0))))))))

def bdCase : Query :=
  .bind .name (.bind .name (.bind .form
    (.both (.different 2 1)
    (.matchWord (iffC (bdC (.arg 2) (.arg 1) (.arg 0)) (allC (.arg 2) (impC (leC (.arg 2) (.arg 1)) (.arg 0))))))))

def indCase : Query :=
  .bind .matrix
    (.matchWord (indC (.arg 0)))

def other : Query :=
  .either eqReflCase
  (.either eqSymmCase
  (.either eqTransCase
  (.either denCase
  (.either ax12Case
  (.either bdCase indCase)))))

def congr_zeroCase : Query :=
  .bind .name (.bind .name
    (.matchWord (impC (eqC (.arg 1) (.arg 0)) (impC (zeroC (.arg 1)) (zeroC (.arg 0))))))

def congr_succLCase : Query :=
  .bind .name (.bind .name (.bind .name
    (.matchWord (impC (eqC (.arg 1) (.arg 0)) (impC (succC (.arg 1) (.arg 2)) (succC (.arg 0) (.arg 2)))))))

def congr_succRCase : Query :=
  .bind .name (.bind .name (.bind .name
    (.matchWord (impC (eqC (.arg 1) (.arg 0)) (impC (succC (.arg 2) (.arg 1)) (succC (.arg 2) (.arg 0)))))))

def congr_leLCase : Query :=
  .bind .name (.bind .name (.bind .name
    (.matchWord (impC (eqC (.arg 1) (.arg 0)) (impC (leC (.arg 1) (.arg 2)) (leC (.arg 0) (.arg 2)))))))

def congr_leRCase : Query :=
  .bind .name (.bind .name (.bind .name
    (.matchWord (impC (eqC (.arg 1) (.arg 0)) (impC (leC (.arg 2) (.arg 1)) (leC (.arg 2) (.arg 0)))))))

def congr_addLCase : Query :=
  .bind .name (.bind .name (.bind .name (.bind .name
    (.matchWord (impC (eqC (.arg 1) (.arg 0)) (impC (addC (.arg 1) (.arg 3) (.arg 2)) (addC (.arg 0) (.arg 3) (.arg 2))))))))

def congr_addMCase : Query :=
  .bind .name (.bind .name (.bind .name (.bind .name
    (.matchWord (impC (eqC (.arg 1) (.arg 0)) (impC (addC (.arg 3) (.arg 1) (.arg 2)) (addC (.arg 3) (.arg 0) (.arg 2))))))))

def congr_addRCase : Query :=
  .bind .name (.bind .name (.bind .name (.bind .name
    (.matchWord (impC (eqC (.arg 1) (.arg 0)) (impC (addC (.arg 3) (.arg 2) (.arg 1)) (addC (.arg 3) (.arg 2) (.arg 0))))))))

def congr_mulLCase : Query :=
  .bind .name (.bind .name (.bind .name (.bind .name
    (.matchWord (impC (eqC (.arg 1) (.arg 0)) (impC (mulC (.arg 1) (.arg 3) (.arg 2)) (mulC (.arg 0) (.arg 3) (.arg 2))))))))

def congr_mulMCase : Query :=
  .bind .name (.bind .name (.bind .name (.bind .name
    (.matchWord (impC (eqC (.arg 1) (.arg 0)) (impC (mulC (.arg 3) (.arg 1) (.arg 2)) (mulC (.arg 3) (.arg 0) (.arg 2))))))))

def congr_mulRCase : Query :=
  .bind .name (.bind .name (.bind .name (.bind .name
    (.matchWord (impC (eqC (.arg 1) (.arg 0)) (impC (mulC (.arg 3) (.arg 2) (.arg 1)) (mulC (.arg 3) (.arg 2) (.arg 0))))))))

def congruence : Query :=
  .either congr_zeroCase
  (.either congr_succLCase
  (.either congr_succRCase
  (.either congr_leLCase
  (.either congr_leRCase
  (.either congr_addLCase
  (.either congr_addMCase
  (.either congr_addRCase
  (.either congr_mulLCase
  (.either congr_mulMCase congr_mulRCase)))))))))

def vac_eqCase : Query :=
  .bind .name (.bind .name (.bind .name
    (.both (.both (.different 0 2) (.different 0 1))
    (.matchWord (impC (eqC (.arg 2) (.arg 1)) (allC (.arg 0) (eqC (.arg 2) (.arg 1))))))))

def vac_zeroCase : Query :=
  .bind .name (.bind .name
    (.both (.different 0 1)
    (.matchWord (impC (zeroC (.arg 1)) (allC (.arg 0) (zeroC (.arg 1)))))))

def vac_succCase : Query :=
  .bind .name (.bind .name (.bind .name
    (.both (.both (.different 0 2) (.different 0 1))
    (.matchWord (impC (succC (.arg 2) (.arg 1)) (allC (.arg 0) (succC (.arg 2) (.arg 1))))))))

def vac_addCase : Query :=
  .bind .name (.bind .name (.bind .name (.bind .name
    (.both (.both (.different 0 3) (.both (.different 0 2) (.different 0 1)))
    (.matchWord (impC (addC (.arg 3) (.arg 2) (.arg 1)) (allC (.arg 0) (addC (.arg 3) (.arg 2) (.arg 1)))))))))

def vac_mulCase : Query :=
  .bind .name (.bind .name (.bind .name (.bind .name
    (.both (.both (.different 0 3) (.both (.different 0 2) (.different 0 1)))
    (.matchWord (impC (mulC (.arg 3) (.arg 2) (.arg 1)) (allC (.arg 0) (mulC (.arg 3) (.arg 2) (.arg 1)))))))))

def vac_leCase : Query :=
  .bind .name (.bind .name (.bind .name
    (.both (.both (.different 0 2) (.different 0 1))
    (.matchWord (impC (leC (.arg 2) (.arg 1)) (allC (.arg 0) (leC (.arg 2) (.arg 1))))))))

def vacuity : Query :=
  .either vac_eqCase
  (.either vac_zeroCase
  (.either vac_succCase
  (.either vac_addCase
  (.either vac_mulCase vac_leCase))))

def axioms : Query :=
  .either propositional (.either quantifier (.either other
    (.either congruence (.either vacuity .basic))))

set_option maxHeartbeats 1000000 in
theorem axioms_num (n : Nat) (σ : Nat → Nat) :
    axioms.num n σ = Schema.unroll n := rfl

variable {m : Model}

def Syntax.ax (g : Syntax m) (w : m.R.Word) : Prop :=
  axioms.eval g w (fun _ => m.R.word [])

theorem Anchors.ax {g : Syntax m} (h : Anchors g) {w : m.R.Word} {n : Nat}
    (hw : w.code = m.R.emb n) : g.ax w ↔ Schema.AxCode n := by
  rw [Syntax.ax,Schema.unroll_iff,← axioms_num n (fun _ => pack [])]
  exact Query.standard h hw (fun _ => m.R.word_code []) axioms

def Syntax.labels (g : Syntax m) : Lines.Labels m.R.Word :=
  ⟨g.form,g.ax,g.name,m.R.word [.imp],m.R.word [.all]⟩

theorem Anchors.labels {g : Syntax m} (h : Anchors g) : m.R.Anchors g.labels :=
  ⟨h.form,h.ax,h.name,rfl,rfl⟩

end SIT.ModelSchema
