import SIT.FragTypedChild
import SIT.FragCheckStream
import SIT.FragCalcPrintForm
import SIT.FragModalReplayDef

/-!
# Transport of ordinary syntax tests to every positive model

The arity counters and the resulting literal-word grammar use only first
level induction. Weakening the induction index leaves the given domain,
operations, graph, assignments and concrete word representation unchanged.
-/

namespace SIT.FragDef
open FragBuss
variable {D : Type} {R : Ops D} {i j : Nat} {H : R.Models i} {Γ : Ctx D}

theorem WNum.reindex {w : WFn H Γ} (hw : WNum H Γ w) (K : R.Models j) :
    WNum K Γ w := ⟨hw.scale,hw.raw⟩

theorem Delta.reindex {f : H.ring.Word → Prop} (hf : Delta H f) (K : R.Models j) :
    Delta K f := by
  intro Γ w hw
  exact hf (hw.reindex H)

end SIT.FragDef

namespace SIT.FragCheck.Concrete
open FragBuss FragDef FragModal Pattern FragScan.Grammar
noncomputable section

variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i) (hi : 1 ≤ i)
    {T : Theory}

def model : FragTable.Model := ⟨D,R,H.weaken hi⟩

def form : H.ring.Word → Prop := tallies.form (model H hi)
def name : H.ring.Word → Prop := fun w => w.isName

theorem form_def : Delta H (form H hi) := by
  intro Γ w hw
  exact tallies.form_def (m := model H hi) (hw.reindex (model H hi).h)

theorem name_def : Delta H (name H) := Delta.isName H

theorem form_anchor {w : H.ring.Word} {n : Nat} (hw : w.code = H.ring.emb n) :
    form H hi w ↔ SIT.Grammar.FormCode n :=
  tallies.form_anchor (m := model H hi) (x := w) hw

include hi in
theorem name_anchor {w : H.ring.Word} {n : Nat} (hw : w.code = H.ring.emb n) :
    name H w ↔ StringArithmetic.IsVar n :=
  FragWord.Word.name_anchor (H.ind.weak hi) hw

variable (hb : R.graphs.Models T.axioms) (hs : FragCalc.Induction T.allowed R.graphs)
    (matrix : H.ring.Word → Prop)

def testsWith : Syntax (Model.ofBuss (T := T) H hb hs) := ⟨form H hi,name H,matrix⟩

theorem closedWith (hT : T.Positive)
    (hm : ∀ {w : H.ring.Word} {n : Nat}, w.code = H.ring.emb n →
      (matrix w ↔ Num.MatrixCode T.allowed n)) :
    Closed hT (testsWith (T := T) H hi hb hs matrix) := by
  refine ⟨⟨fun h => form_anchor H hi h,fun h => name_anchor H hi h,hm⟩,?_,?_,?_,?_,?_⟩
  · intro a ha
    exact tallies.form_neg (m := model H hi) (a := a) ha
  · intro a b ha hb'
    exact tallies.form_imp (m := model H hi) (a := a) (b := b) ha hb'
  · intro a b ha hb'
    exact tallies.form_iff_tag (m := model H hi) (a := a) (b := b) ha hb'
  · intro x a hx ha
    exact tallies.form_all (m := model H hi) (a := x) (b := a) hx ha
  · intro x y a hx hy ha
    change form H hi (FragWord.Word.cat (H.ind.weak hi) (H.ring.word [.bd])
      (FragWord.Word.cat (H.ind.weak hi) (FragWord.Word.cat (H.ind.weak hi) x y) a))
    rw [FragWord.Word.cat_assoc]
    exact tallies.form_bd (m := model H hi) (a := x) (b := y) (c := a) hx hy ha

end
end SIT.FragCheck.Concrete
