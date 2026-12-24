import SIT.FragNodeLayout
import SIT.SharpMarks

/-!
# Single-copy constructor descriptions at rank zero

The header and per-operand prefixes are ordinary fixed token strings.
The name relation N and the table lookup T are used once per operand.
-/
namespace SIT.Sharp.Recast.Build
open Words Grammar
open FragNode (Layout)
noncomputable section
variable {m : World}
abbrev Map (m : World) := m.R.Word → m.R.Word → Prop

def input (N T : Map m) (b : Bool) (a z : m.R.Word) : Prop :=
  if b then tallies.form m a ∧ T a z else a.isName ∧ N a z

def parts (L : Layout) (N T : Map m) (d : Tok) : List Bool → m.R.Word → m.R.Word → Prop
  | [], x, y => x = m.stream.empty ∧ y = m.stream.empty
  | b :: bs, x, y =>
    ∃ a u, x = a ⋄ u ∧ ∃ z v, y = m.R.word (L.pre d bs.length) ⋄ z ⋄ v ∧
       input N T b a z ∧ parts L N T d bs u v

def node (L : Layout) (N T : Map m) (a b : m.R.Word) :=
  ∃ d ∈ formTags, ∃ x y, a = m.R.word [d] ⋄ x ∧ b = m.R.word (L.header d) ⋄ y ∧
    parts L N T d (slots d) x y

def body (L : Layout) (N T : Map m) (M : m.R.Word → Prop) (a b : m.R.Word) :=
  (M a ∧ node L N T a b) ∨ (¬M a ∧ b = m.R.word (word L.fallback))

end
end SIT.Sharp.Recast.Build
