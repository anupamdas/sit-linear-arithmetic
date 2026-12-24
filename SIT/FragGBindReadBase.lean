import SIT.FragGBindInputs
import SIT.FragGBindGuard
import SIT.FragNodePrinted

/-! # The assignment of description words to all keys in a guard template -/
namespace SIT.FragNode.GBind
open FragScan FragScan.Grammar FragLengthGraph Words
open FragTable (Model)
noncomputable section
variable {m : Model}

def Reads (W : List Nat) (ρ : Nat → m.R.Word) (z : P → m.R.Word) : Tree → Prop
  | .input j => Names.graph W m (ρ j) (z (key (.input j)))
  | .lit j => Names.graph W m (m.R.word (varWord j)) (z (key (.lit j)))
  | .fixed B => z (key (.fixed B)) = m.R.word (word (desc W B))
  | .one d a => (slots d).length = 1 ∧
      z (key (.one d a)) = m.R.word ((layout W).header d) ⋄
        m.R.word ((layout W).pre d 0) ⋄ z (key a)
  | .two d a b => (slots d).length = 2 ∧
      z (key (.two d a b)) = m.R.word ((layout W).header d) ⋄
        m.R.word ((layout W).pre d 1) ⋄ z (key a) ⋄ m.R.word ((layout W).pre d 0) ⋄ z (key b)
  | .three d a b c => (slots d).length = 3 ∧
      z (key (.three d a b c)) = m.R.word ((layout W).header d) ⋄
        m.R.word ((layout W).pre d 2) ⋄ z (key a) ⋄ m.R.word ((layout W).pre d 1) ⋄
        z (key b) ⋄ m.R.word ((layout W).pre d 0) ⋄ z (key c)

structure Read (W : List Nat) (t : m.R.Word) (ρ : Nat → m.R.Word) (a : m.R.Word)
    (u : Tree) (z : P → m.R.Word) : Prop where
  binder : Names.graph W m (ρ 0) (z binderKey)
  bodyLookup : m.stream.lookup t a (z body)
  tailLookup : m.stream.lookup t (m.R.word [.imp] ⋄ u.eval ρ ⋄ a) (z tailKey)
  tailEq : z tailKey = m.R.word ((layout W).header .imp) ⋄
    m.R.word ((layout W).pre .imp 1) ⋄ z (key u) ⋄
    m.R.word ((layout W).pre .imp 0) ⋄ z body
  nodes : ∀ s ∈ u.nodes, Reads W ρ z s
  input : ∀ j ∈ u.used, Names.graph W m (ρ j) (z (key (.input j)))
  ready : ∀ j, Wrapped W (z j) ∧ m.M.le (z j).scale
    (FragTable.power m (m.R.word [.all] ⋄ ρ 0 ⋄ m.R.word [.imp] ⋄ u.eval ρ ⋄ a).scale (Pass.cost W))
end
end SIT.FragNode.GBind
