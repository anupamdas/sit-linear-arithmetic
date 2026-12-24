import SIT.FragNodeTests
import SIT.FragModalProvAt
import SIT.NodeCert

/-!
# Certificates of unique existence and syntax type

The fixed certificate has exactly the shape used for the full Hilbert
calculus. Its interpretation here uses the fragment grammar and printer.
-/
namespace SIT.FragNode
open Form Semantics FragModal FragModal.Model
open NodeCert (cert leaf)

variable {T : Theory} {m : Model T} (hp : T.Positive) {P : Type}

noncomputable def line (F : Fm) (b : m.R.Word) :=
  print hp (fun _ : Bool => b) (leaf F)

theorem line_print (F : Fm) (f : P → m.R.Word) (A : Form P) :
    print hp f (cert F ((fol P).atVar 0 A)) = line hp F (print hp f A) := by
  simp only [line,leaf,cert,conj,ex,Logic.atVar,if_true,if_neg (by decide : 2 ≠ 0)]
  simp only [fol,print,print_embed, Form.eq]

def State (m : FragTable.Model) (Q : Test) (p : m.D → Prop) :=
  (∃ a, p a) ∧ ∀ a, p a →
    (∃ w : m.R.Word, w.code = a ∧ Q m w) ∧ ∀ b, p b → a = b

theorem sat_cert {m : FragTable.Model} (U : P → m.D → Prop) (σ : Val m.D)
    {Q : Test} (g : Graph [0] (coded Q)) {p : m.D → Prop} {A : Nat → Form P}
    (ha : ∀ σ j, Aux.sat m.M U σ (A j) ↔ p (σ j)) :
    Aux.sat m.M U σ (cert g.body A) ↔ State m Q p := by
  simp only [cert,Aux.sat_conj,Aux.sat_ex,Aux.sat,Aux.sat_embed,
    ha,g.sat,coded,Form.eq,Str.atomic,set_self,set_other (by decide : 0 ≠ 2)]
  rfl

end SIT.FragNode
