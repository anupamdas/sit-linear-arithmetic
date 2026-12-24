import SIT.FragNodeCert
import SIT.FragCheckPreserveAll
import SIT.FragGuardMarkDef

/-!
# The certificate invariant of the guarded table pass

Every row requires formation, plus each true side condition on its
source. For the rank checks we retain both signs at every level up to
the level of the target. The finite list is fixed before inspecting a
model or input proof. Only a positive definition of the invariant is
needed for induction.
-/
namespace SIT.FragNode.Pass
open FragBuss FragDef FragScan FragTable FragMatrixScan FragCheck FragPresentation FragLengthGraph
open Semantics
noncomputable section
variable {m : Model} {Γ : Ctx m.D} {i : Nat} {q t a b : WFn m.h Γ}

inductive Request where
  | form | well | absent
  | sign (level : Nat) (positive : Bool)
  | matrix
  deriving DecidableEq

def requests (i : Nat) : List Request :=
  .form :: .well :: .absent :: .matrix ::
    (List.range (i+1)).flatMap (fun k => [.sign k true,.sign k false])

def needed (i : Nat) (a : m.R.Word) : Request → Prop
  | .form => True
  | .well => WellBounds a
  | .absent => Absent a
  | .sign k b => Guarded.holds m lengthF k b a
  | .matrix => Guarded.matrix m lengthF i a

def test (i : Nat) : Request → Fm
  | .form => isForm.body
  | .well => isWellBound.body
  | .absent => isAbsent.body
  | .sign k b => (isRank lengthF k b).body
  | .matrix => (isMatrix lengthF i).body

def cert (i : Nat) (b : m.R.Word) (r : Request) :=
  line (m := m.h.toGraphModel) (positive (Nat.le_refl 1)) (test i r) b

def items (i : Nat) (q a b : m.R.Word) (l : List Request) :=
  ∀ r ∈ l, needed i a r → m.stream.member q (cert i b r)

def certified (i : Nat) (t q : m.R.Word) :=
  ∀ u a b, m.stream.row t u a b → items i q a b (requests i)

abbrev labels (i : Nat) :=
  FragU.Checker.labels (extension lengthF) (FragU.Checker.tests lengthF i)

def good (i : Nat) (q : m.R.Word) :=
  m.stream.good (m.stream.ok (labels i m)) q

def invariant (i : Nat) (t q : m.R.Word) := good i q ∧ certified i t q

theorem needed_def (i : Nat) (ha : WNum m.h Γ a) (r : Request) :
    Both m.O Γ (fun x => needed i (a x) r) := by
  cases r with
  | form => exact (ha.eq ha).congr (by simp [needed])
  | well => exact well_bounds_def m ha
  | absent => exact ha.absent
  | sign k b => exact Guarded.holds_def m lengthF k b ha
  | matrix => exact Guarded.matrix_def m lengthF i ha

theorem cert_num (i : Nat) (hb : WNum m.h Γ b) (r : Request) :
    WNum m.h Γ (fun x => cert i (b x) r) :=
  WNum.print (Nat.le_refl _) (f := fun x (_ : Bool) => b x) (fun _ => hb)
    (NodeCert.leaf (test i r))

theorem items_def (i : Nat) (hq : WNum m.h Γ q) (ha : WNum m.h Γ a) (hb : WNum m.h Γ b)
    (l : List Request) : Both m.O Γ (fun x => items i (q x) (a x) (b x) l) := by
  induction l with
  | nil => exact (ha.eq ha).congr (by simp [items])
  | cons r rs ih =>
    have e := (needed_def i ha r).imp (hq.member (cert_num i hb r) (Nat.le_refl _))
    exact (e.and ih).congr (fun _ => by simp [items])

theorem certified_def (i : Nat) (ht : WNum m.h Γ t) (hq : WNum m.h Γ q) :
    Both m.O Γ (fun x => certified i (t x) (q x)) :=
  ht.eachRow (Nat.le_refl _) (G := fun x _ a b => items i (q x) a b (requests i))
    (fun {_ _} e {_ _ _} _ ha hb => items_def i (hq.lift e) ha hb _)

variable {D : Type} {R : Ops D} (H : R.Models i) (hi : 1 ≤ i)
local notation "μ" => FragPositive.words H hi

theorem label_def (Γ : Ctx D) : LabelBoth (μ).h Γ (labels i (μ)) := by
  have h := GuardBridge.labels_def H hi FragU.cleanLength (FragPositive.length_meaning H hi) Γ
  unfold labels
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (FragPositive.length_meaning H hi)]
  exact ⟨⟨h.impTag.scale,h.impTag.raw⟩,⟨h.allTag.scale,h.allTag.raw⟩,
    fun {_ _} e {_} ha => h.form e ⟨ha.scale,ha.raw⟩,
    fun {_ _} e {_} ha => h.ax e ⟨ha.scale,ha.raw⟩,
    fun {_ _} e {_} ha => h.name e ⟨ha.scale,ha.raw⟩⟩

theorem invariant_def {Γ : Ctx D} {t q : WFn (μ).h Γ}
    (ht : WNum (μ).h Γ t) (hq : WNum (μ).h Γ q) :
    Both R Γ (fun x => invariant i (m := μ) (t x) (q x)) :=
  ((label_def H hi Γ).good (Nat.le_refl _) hq).and (certified_def (m := μ) i ht hq)

theorem empty (m : Model) (i : Nat) : invariant i m.stream.empty m.stream.empty :=
  ⟨m.stream.good_empty,fun _ _ _ r => (m.stream.no_row_empty r).elim⟩

theorem items.extend {q u a b : m.R.Word} {l : List Request} (h : items i q a b l)
    (e : ∃ z, u = m.stream.cat q z) : items i u a b l := by
  obtain ⟨z,rfl⟩ := e
  exact fun r hr ha => m.stream.member_left (h r hr ha)

theorem certified.store {t q u a b : m.R.Word} (h : certified i t q)
    (br : m.stream.breakAt t) (ea : m.stream.entry a) (eb : m.stream.entry b)
    (e : ∃ z, u = m.stream.cat q z) (g : items i u a b (requests i)) :
    certified i (m.stream.store t a b) u := by
  intro r c d hr
  rcases (m.stream.row_store_iff br ea eb).mp hr with h' | ⟨_,rfl,rfl⟩
  · exact (h r c d h').extend e
  · exact g

end
end SIT.FragNode.Pass
