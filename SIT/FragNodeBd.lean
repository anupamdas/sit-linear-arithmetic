import SIT.FragNodeCertify
import SIT.FragCalcNameType
import SIT.FragCheckBinaryStable

/-!
# Local certificate requirements for an ordinary bounded quantifier

The negative rank stays at its own level. The positive rank reads the
negative rank of the child one level below, and requires level at least
two. The bound-name inequality is needed for well-formed bounds and
matrix admission, but is not a side condition of bare formation.
-/
namespace SIT.FragNode.Pass.Bd
open FragScan FragMatrixScan FragCheck FragLengthGraph Words
open FragTable (Model)
open FragScan.Grammar (tallies)
noncomputable section
variable {m : Model} {i : Nat} {v w a : m.R.Word} {r : Request}

def avoid : Request → Bool
  | .matrix | .absent => true
  | _ => false

def separate : Request → Bool
  | .matrix | .well => true
  | _ => false

def allowed (i : Nat) : Request → Prop
  | .sign k true => 2 ≤ k
  | .sign k false => 1 ≤ k
  | .matrix => 2 ≤ i
  | _ => True

def children (i : Nat) : Request → List Request
  | .sign k true => [.sign (k-1) false]
  | .sign k false => [.sign k false]
  | .matrix => [.well,.absent,.sign (i-1) false]
  | r => [r]

theorem valid_requests (h : r ∈ requests i) : ∀ j ∈ children i r, j ∈ requests i := by
  have sign (k : Nat) (hk : k ≤ i) : Request.sign k false ∈ requests i := by
    simp [requests,List.mem_flatMap,Nat.lt_succ_of_le hk]
  cases r with
  | form | well | absent => simpa [children] using h
  | matrix =>
    intro j hj
    simp only [children,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · simp [requests]
    · simp [requests]
    · exact sign _ (Nat.sub_le ..)
  | sign k b =>
    cases b
    · simpa [children] using h
    · simp [requests,List.mem_flatMap] at h
      simpa [children] using sign (k-1) (by omega)

theorem of_form (ha : tallies.form m a) (i : Nat) (r : Request) :
    criterion i r m a ↔ needed i a r := by
  cases r
  · exact iff_true_intro ha
  all_goals exact Iff.rfl

def source (v w a : m.R.Word) := m.R.word [.bd] ⋄ v ⋄ w ⋄ a

private theorem rank (hv : v.isName) (hw : w.isName) (ha : tallies.form m a)
    (k : Nat) (b : Bool) :
    Guarded.holds m lengthF k b (source v w a) ↔
      allowed i (.sign k b) ∧ Guarded.holds m lengthF (if b then k-1 else k) false a := by
  rw [source,Guarded.bd (tallies.form_bd hv hw ha) hv hw ha]
  cases b <;> cases k <;> simp [Guarded.quantified,allowed,Guarded.prior]

private theorem absent (hv : v.isName) (hw : w.isName) :
    Absent (source v w a) ↔ v ≠ m.R.word (varWord 1) ∧ w ≠ m.R.word (varWord 1) ∧ Absent a := by
  rw [source,Absent.cat_iff (Ends.token (by decide)),and_iff_right (Absent.token (by decide)),
    Absent.cat_iff (Ends.name hv),Absent.name_iff hv,Absent.cat_iff (Ends.name hw),
    Absent.name_iff hw]

theorem requirements (hv : v.isName) (hw : w.isName) (ha : tallies.form m a)
    (i : Nat) (r : Request) :
    criterion i r m (source v w a) ↔
      allowed i r ∧ (avoid r → v ≠ m.R.word (varWord 1)) ∧
      (avoid r → w ≠ m.R.word (varWord 1)) ∧ (separate r → v ≠ w) ∧
      ∀ t ∈ children i r, criterion i t m a := by
  have f := tallies.form_bd hv hw ha
  have g : WellBounds (source v w a) ↔ v ≠ w ∧ WellBounds a := WellBounds.bd_iff hv hw
  have u := absent (a := a) hv hw
  cases r with
  | form => simp [criterion,source,children,allowed,avoid,separate,ha,f]
  | absent => simp [criterion,u,children,allowed,avoid,separate]
  | well => simp [criterion,g,children,allowed,avoid,separate]
  | sign k b =>
    cases b <;> simp [criterion,rank (i := i) hv hw ha,children,avoid,separate]
  | matrix =>
    have e : (Fold.parser m).form (source v w a) := f
    simp only [criterion,Guarded.matrix,e,and_iff_right,g,u,rank (i := i) hv hw ha]
    simp [allowed,avoid,separate,children,criterion,and_assoc,and_comm,and_left_comm]

end
end SIT.FragNode.Pass.Bd
