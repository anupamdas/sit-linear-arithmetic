import SIT.SharpNodeGraph
import SIT.SharpSyntax

/-!
# Arithmetic tests used in certificates

Each formula has just the indicated free slots. Its specification
ranges over every model of level zero, on arbitrary internal
codes. In particular it can be used under a quantifier in a template.
-/
namespace SIT.Sharp.Node
open FragBuss MatrixScan FragPresentation Semantics
noncomputable section

abbrev Test := ∀ m : World, m.R.Word → Prop

def coded (P : Test) : Property := fun m σ => ∃ w : m.R.Word, w.code = σ 0 ∧ P m w

def unaryGraph (P : Test) (h : Matcher.Definable P) : Graph [0] (coded P) :=
  Classical.choice (graph (P := coded P)
    ((arg 0 (by decide)).readWord (F := fun m _ w => P m w) (fun {_ _} _ {_} hw => h hw))
    (by intro m σ τ e; simp only [coded,e 0 (by decide)]) (by simp))

def isForm : Graph [0] (coded Grammar.tallies.form) :=
  unaryGraph _ (fun hw => Grammar.tallies.form_def hw)

def isName : Graph [0] (coded fun _ a => a.isName) :=
  unaryGraph _ (fun hw => hw.isName)

def isAbsent : Graph [0] (coded fun _ a => Absent a) :=
  unaryGraph _ (fun hw => hw.absent)

def isWellBound : Graph [0] (coded fun _ a => WellBounds a) :=
  unaryGraph _ (fun hw => hw.wellBounds)

def isPass (L : Fm) : Graph [0] (coded fun m => Syntax.pass Grammar.tallies L (m := m)) :=
  unaryGraph _ (fun hw => Syntax.pass_def Grammar.tallies L hw)

def isMatrix : Graph [0] (coded fun m => (Syntax.exam m).matrix) :=
  unaryGraph _ Syntax.defined.matrix

def isAx : Graph [0] (coded fun m => (Matcher.labels Syntax.exam m).ax) :=
  unaryGraph _ Syntax.defined.labels_def.ax

theorem at_word {P : Test} (g : Graph [0] (coded P)) (m : World) (σ : Val m.D)
    {w : m.R.Word} (h : σ 0 = w.code) :
    m.M.sat σ g.body ↔ P m w := by
  rw [g.sat]
  exact ⟨fun ⟨u,hu,p⟩ => FragWord.Word.code_inj m.ind (hu.trans h) ▸ p,
    fun p => ⟨w,h.symm,p⟩⟩

end
end SIT.Sharp.Node
