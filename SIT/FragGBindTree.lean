import SIT.FragNodeExact
import SIT.AuxCode

/-! # The nine printed instruction guards with symbolic name arguments -/
namespace SIT.FragNode.GBind
open Words FragLengthGraph FragScan FragScan.Grammar
open FragPresentation.GuardWord (Active Arg)
open FragTable (Model)
noncomputable section

inductive Tree
  | input (j : Nat)
  | lit (j : Nat)
  | fixed (B : Fm)
  | one (d : Tok) (a : Tree)
  | two (d : Tok) (a b : Tree)
  | three (d : Tok) (a b c : Tree)
  deriving DecidableEq

def Tree.eval {m : Model} (ρ : Nat → m.R.Word) : Tree → m.R.Word
  | .input j => ρ j
  | .lit j => m.R.word (varWord j)
  | .fixed B => m.R.word (word B)
  | .one d a => m.R.word [d] ⋄ a.eval ρ
  | .two d a b => m.R.word [d] ⋄ a.eval ρ ⋄ b.eval ρ
  | .three d a b c => m.R.word [d] ⋄ a.eval ρ ⋄ b.eval ρ ⋄ c.eval ρ

def Tree.used : Tree → List Nat
  | .input j => [j]
  | .lit _ | .fixed _ => []
  | .one _ a => a.used
  | .two _ a b => a.used ++ b.used
  | .three _ a b c => a.used ++ b.used ++ c.used

def Tree.wf (i : Bool) : Tree → Bool
  | .input _ | .lit _ => !i
  | .fixed _ => i
  | .one d a => i && decide (d ∈ formTags) &&
      match slots d with
      | [j] => a.wf j
      | _ => false
  | .two d a b => i && decide (d ∈ formTags) &&
      match slots d with
      | [j,k] => a.wf j && b.wf k
      | _ => false
  | .three d a b c => i && decide (d ∈ formTags) &&
      match slots d with
      | [j,k,l] => a.wf j && b.wf k && c.wf l
      | _ => false

def Valid {m : Model} (t : Tree) (ρ : Nat → m.R.Word) :=
  Active (ρ 0) ∧ ∀ j ∈ t.used, j ≠ 0 → Arg (ρ 0) (ρ j)

def size (a x : Tree) : Tree :=
  .two .all (.lit 2) (.two .imp (.two .eq (.lit 2) a)
    (.two .all (.lit 3) (.two .imp (.two .eq (.lit 3) x) (.fixed lengthF))))

def half : Tree :=
  .two .all (.lit 4) (.two .imp (.three .add (.input 0) (.input 0) (.lit 4))
    (.two .imp (.one .neg (.two .eq (.lit 4) (.input 1))) (.two .succ (.lit 4) (.input 1))))

def sharp : Tree :=
  .two .all (.lit 4) (.two .imp (size (.input 1) (.lit 4)) (.two .le (.input 0) (.lit 4)))

def shift : Tree :=
  .two .all (.lit 3) (.two .imp (.two .eq (.lit 3) (.input 2))
    (.two .all (.lit 2) (.two .imp (.two .eq (.lit 2) (.input 1))
      (.two .all (.lit 4) (.two .imp (.two .eq (.lit 4) (.input 0))
        (.fixed (FragPresentation.MSP.matrix lengthF)))))))

def patterns : List Tree :=
  [.one .zero (.input 0),.two .eq (.input 1) (.input 0),.two .succ (.input 1) (.input 0),
    half,size (.input 1) (.input 0),sharp,
    .three .add (.input 1) (.input 2) (.input 0),
    .three .mul (.input 1) (.input 2) (.input 0),shift]

theorem wf {t : Tree} (h : t ∈ patterns) : t.wf true = true := by
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end
end SIT.FragNode.GBind

namespace SIT.FragNode.GBind
open Words

/-- External indexing needed for completeness with auxiliary letters. -/
def Tree.encode : Tree → Fm
  | .input i => .atom (.zero i)
  | .lit i => .atom (.eq i i)
  | .fixed B => .iff B B
  | .one d a => .all (digit d) a.encode
  | .two d a b => .bd (digit d) 0 (.imp a.encode b.encode)
  | .three d a b c => .neg (.bd (digit d) 0 (.imp a.encode (.imp b.encode c.encode)))

theorem Tree.encode_inj {t u : Tree} (e : t.encode = u.encode) : t = u := by
  induction t generalizing u with
  | input | lit | fixed => cases u <;> simp_all [encode]
  | one d a ih =>
    cases u <;> simp [encode] at e ⊢
    exact ⟨digit_inj e.1,ih e.2⟩
  | two d a b ih ig =>
    cases u <;> simp [encode] at e ⊢
    exact ⟨digit_inj e.1,ih e.2.1,ig e.2.2⟩
  | three d a b c ih ig ik =>
    cases u <;> simp [encode] at e ⊢
    exact ⟨digit_inj e.1,ih e.2.1,ig e.2.2.1,ik e.2.2.2⟩

instance Tree.index : Aux.Index Tree where
  number t := Words.code t.encode
  inj h := Tree.encode_inj (Words.code_inj h)

end SIT.FragNode.GBind
