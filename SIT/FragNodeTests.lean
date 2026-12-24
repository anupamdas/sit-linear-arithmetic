import SIT.FragNodeGraph
import SIT.FragPositive

/-!
# Arithmetic tests used in certificates

Each formula has just the indicated free slots. Its specification
ranges over every model of the first level, on arbitrary internal
codes. In particular it can be used under a quantifier in a template.
-/
namespace SIT.FragNode
open FragBuss FragU FragTable FragScan FragMatrixScan FragCheck FragPresentation Semantics
noncomputable section

abbrev Test := ∀ m : Model, m.R.Word → Prop

def coded (P : Test) : Property := fun m σ => ∃ w : m.R.Word, w.code = σ 0 ∧ P m w

def unaryGraph (P : Test) (h : FragU.Checker.Uniform P) : Graph [0] (coded P) :=
  Classical.choice (graph (P := coded P)
    ((arg 0 (by decide)).readWord (F := fun m _ w => P m w) (fun {_ _} _ {_} hw => h hw))
    (by intro m σ τ e; simp only [coded,e 0 (by decide)]) (by simp))

def isForm : Graph [0] (coded Grammar.tallies.form) :=
  unaryGraph _ (fun hw => hw.form)

def isName : Graph [0] (coded fun _ a => a.isName) :=
  unaryGraph _ (fun hw => hw.isName)

def isAbsent : Graph [0] (coded fun _ a => Absent a) :=
  unaryGraph _ (fun hw => hw.absent)

def isWellBound : Graph [0] (coded fun _ a => WellBounds a) :=
  unaryGraph _ (fun hw => hw.wellBounds)

def isRank (L : Fm) (k : Nat) (b : Bool) :
    Graph [0] (coded fun m => Guarded.holds m L k b) :=
  unaryGraph _ (fun hw => hw.guardedRank L k b)

def isMatrix (L : Fm) (i : Nat) :
    Graph [0] (coded fun m => Guarded.matrix m L i) :=
  unaryGraph _ (fun hw => hw.guardedMatrix L i)

def isAx (L : Fm) (i : Nat) :
    Graph [0] (coded fun m =>
      (FragU.Checker.labels (extension L) (FragU.Checker.tests L i) m).ax) :=
  unaryGraph _ (FragU.Checker.label_def L i).ax

theorem at_word {P : Test} (g : Graph [0] (coded P)) (m : Model) (σ : Val m.D)
    {w : m.R.Word} (h : σ 0 = w.code) :
    m.M.sat σ g.body ↔ P m w := by
  rw [g.sat]
  exact ⟨fun ⟨u,hu,p⟩ => FragWord.Word.code_inj m.ind (hu.trans h) ▸ p,
    fun p => ⟨w,h.symm,p⟩⟩

end
end SIT.FragNode
