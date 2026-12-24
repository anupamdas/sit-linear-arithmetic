import SIT.SharpNodeTests
import SIT.SharpTemplates
import SIT.NodeCert

/-!
# Certificates of unique existence and syntax type

The fixed certificate has exactly the shape used for the full Hilbert
calculus. Its interpretation here uses the fragment grammar and printer.
-/
namespace SIT.Sharp.Node
open Form Semantics
open NodeCert (cert leaf)

variable {m : World} {P : Type}

noncomputable def line (F : Fm) (b : m.R.Word) :=
  Syntax.printed (fun _ : Bool => b) (leaf F)

theorem line_print (F : Fm) (f : P → m.R.Word) (A : Form P) :
    Syntax.printed f (cert F ((fol P).atVar 0 A)) = line F (Syntax.printed f A) := by
  simp only [Syntax.printed,line,leaf,cert,conj,ex,Logic.atVar,if_true,if_neg (by decide : 2 ≠ 0)]
  simp only [fol,FragModal.Model.print,FragModal.Model.print_embed, Form.eq]

def State (m : World) (Q : Test) (p : m.D → Prop) :=
  (∃ a, p a) ∧ ∀ a, p a →
    (∃ w : m.R.Word, w.code = a ∧ Q m w) ∧ ∀ b, p b → a = b

theorem sat_cert {m : World} (U : P → m.D → Prop) (σ : Val m.D)
    {Q : Test} (g : Graph [0] (coded Q)) {p : m.D → Prop} {A : Nat → Form P}
    (ha : ∀ σ j, Aux.sat m.M U σ (A j) ↔ p (σ j)) :
    Aux.sat m.M U σ (cert g.body A) ↔ State m Q p := by
  simp only [cert,Aux.sat_conj,Aux.sat_ex,Aux.sat,Aux.sat_embed,
    ha,g.sat,coded,Form.eq,Str.atomic,set_self,set_other (by decide : 0 ≠ 2)]
  rfl

variable {Q : Test} {p : m.D → Prop}

theorem State.extract (c : State m Q p) :
    ∃ v : m.R.Word, Q m v ∧ ∀ a, p a ↔ a = v.code := by
  obtain ⟨a,ha⟩ := c.1
  obtain ⟨⟨v,e,h⟩,un⟩ := c.2 a ha
  exact ⟨v,h,fun b => ⟨fun g => (un _ g).symm.trans e.symm,fun g => (g.trans e).symm ▸ ha⟩⟩

theorem state_of {v : m.R.Word} (h : Q m v) (e : ∀ a, p a ↔ a = v.code) :
    State m Q p := by
  refine ⟨⟨_, (e _).mpr rfl⟩,?_⟩
  intro a ha
  exact ⟨⟨_,((e a).mp ha).symm,h⟩,fun b hb => ((e a).mp ha).trans ((e b).mp hb).symm⟩

theorem State.valid (c : State m Q p) {v : m.R.Word} (hv : p v.code) : Q m v := by
  obtain ⟨w,hw,e⟩ := c.extract
  exact (FragWord.Word.code_inj m.ind ((e _).mp hv)).symm ▸ hw

end SIT.Sharp.Node
