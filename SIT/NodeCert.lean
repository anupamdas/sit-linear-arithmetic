import SIT.AuxTypes
import SIT.AuxCanonical
import SIT.ModelTemplate
import SIT.NodeLayout

/-! Fixed certificates for unique existence and a positive syntax property. -/
namespace SIT.NodeCert
open Form Semantics Scan Aux
open Param (Model)
open Scan.Grammar (counts)

variable {P : Type} {m : Model}

def cert (F : Fm) (p : Nat → Form P) : Form P :=
  conj (ex 0 (p 0)) (all 0 (imp (p 0) (conj F.embed (all 2 (imp (p 2) (Form.eq 0 2))))))

def leaf (F : Fm) : Form Bool := cert F ((fol Bool).atVar 0 (hole false 0))

def line (F : Fm) (b : m.R.Word) := Stable.print (fun _ : Bool => b) (leaf F)

theorem cert_wf {F : Fm} (h : F.WF) {p : Nat → Form P} (hp : ∀ i, (p i).WF) :
    (cert F p).WF :=
  ⟨hp _,hp _,(wf_embed _).mpr h,hp _,trivial⟩

theorem line_form (F : Fm) {b : m.R.Word} (h : counts.form m b) :
    counts.form m (line F b) := Stable.form (fun _ => h) _

theorem line_fits {b : m.R.Word} (F : Fm) (u : m.D) (hu : m.M.le (m.R.emb 16) u)
    (hb : m.M.le b.scale u) : m.M.le (line F b).scale (power m u (leaf F).len) :=
  Stable.print_bound hu (fun _ => hb) _

theorem line_print (F : Fm) (f : P → m.R.Word) (A : Form P) :
    Stable.print f (cert F ((fol P).atVar 0 A)) = line F (Stable.print f A) := by
  simp only [line,leaf,cert,conj,ex,Logic.atVar,if_true,if_neg (by decide : 2 ≠ 0)]
  simp only [fol,Stable.print,Stable.print_embed, Form.eq]
end SIT.NodeCert
