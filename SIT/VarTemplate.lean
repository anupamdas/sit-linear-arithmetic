import SIT.NodeType
import SIT.NameInternal

/-!
# Templates for positive name tests in the certificate pass

The certificate of the parent already records whether its index is
zero. Thus the inequality against index one at the child needs only
a single additional digit step. The initial name needs no digit.
-/
namespace SIT.VarCert
open Form Semantics Scan Words
open Param (Model)
open NameTemplates (F Family arg State raw body prev certified)
open NodeCert (Mode varTest variableClass)
open Arithmetic (base)

inductive Op
  | initial
  | digit (z b : Bool)

def flag : Op → Bool
  | .initial => true
  | .digit z _ => z

def mode : Op → Mode → Mode
  | .initial, s => s
  | .digit z b, s => if z && b then .plain else s

noncomputable def family : Op → Family
  | .initial => hole false
  | .digit _ b => arg (raw false b)

noncomputable def out (W : List Nat) : Op → F
  | .initial => prev W false
  | .digit _ b => body W false b

noncomputable def task (d : Op) (s : Mode) : F :=
  imp (NameTemplates.cert (flag d) (hole false))
    (NodeCert.cert (varTest (mode d s)) (family d))

noncomputable def block (W : List Nat) (d : Op) (s : Mode) : F :=
  imp (certified W false (flag d)) (NodeCert.cert (varTest (mode d s)) (arg (out W d)))

variable {m : Model} {s : Mode} {W : List Nat}

theorem has {z : Bool} {p : m.D → Prop} (h : State m z p)
    (hne : s = .absent → ∀ x, p x → x ≠ (m.R.word (varWord 1)).code) :
    NodeCert.Has (variableClass s) m p := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨⟨w,rfl,hw⟩,_,uniq⟩ := h.2 a ha
  refine ⟨w,⟨hw,?_⟩,fun x => ⟨fun hx => (uniq x hx).symm,by rintro rfl; exact ha⟩⟩
  exact fun e f => hne e _ ha (congrArg _ f)

theorem valid (m : Model) (U : Bool → m.D → Prop) (σ : Val m.D) (d : Op) (s : Mode) :
    Aux.sat m.M U σ (task d s) := by
  rw [task,Aux.sat,NameTemplates.sat_cert m U _ σ (p := U false) (fun _ _ => Iff.rfl)]
  intro h
  change Aux.sat m.M U σ (NodeCert.cert (variableClass (mode d s)).formula (family d))
  cases d with
  | initial =>
    apply (NodeCert.sat_cert_var (variableClass s) m U σ false).mpr
    apply has h
    intro _ x hx e
    have e0 : x = (m.R.word (varWord 0)).code := by
      rw [m.R.word_code]
      exact (h.2 x hx).2.1.mpr rfl
    exact Stable.name_ne (by decide : 0 ≠ 1) m (RingOps.Word.code_inj m.ind (e0.symm.trans e))
  | digit z b =>
    apply (NodeCert.sat_cert_node (variableClass (mode (.digit z b) s)) m U σ
      (NameTemplates.sat_raw m U false b)).mpr
    apply has (h.next b)
    rintro hs x ⟨y,d,hy⟩ e
    rw [m.R.word_code] at e
    rw [e] at d
    obtain ⟨e',rfl⟩ := d.injective (NameFormulas.Digit.standard m true 0)
    have hz := (h.2 y hy).2.1.mp e'
    change z = true at hz
    simp [mode,hz] at hs

theorem provable (d : Op) (s : Mode) : Provable base (task d s) := by
  apply Aux.complete
  · refine ⟨NameTemplates.cert_wf _ (fun _ => trivial),
      NodeCert.cert_wf (variableClass (mode d s)).wf ?_⟩
    intro i
    cases d with
    | initial => trivial
    | digit _ _ => exact NameTemplates.arg_wf (NameTemplates.raw_wf ..) _
  · intro D nd M hb hi U σ
    exact valid ⟨D,M,ringOps hb,hi⟩ U σ d s

private theorem cert_subst (W : List Nat) (z : Bool) :
    (NameTemplates.cert z (hole false)).subst (pass W 0) = certified W false z := by
  cases z <;> simp only [NameTemplates.cert,NameTemplates.zeroTest,conj,ex,Form.eq,
    subst_embed,subst] <;> rfl

private theorem subst_test (f : Fm) (p : Family) (g : Bool → Family) :
    (NodeCert.cert f p).subst g = NodeCert.cert f (fun i => (p i).subst g) := by
  simp only [NodeCert.cert,conj,ex,Form.eq,subst_embed,subst]

private theorem rewrap (hw : 0 ∉ W) (b : Bool) (s : Mode) :
    Stable base (imp ((NodeCert.cert (varTest s) (arg (raw false b))).subst (pass W 0))
      (NodeCert.cert (varTest s) (arg (body W false b)))) := by
  have h := Stable.rewrap_context (b := base) (W := W) 0 (NodeCert.cert (varTest s) (hole false))
    (NodeCert.var_cert_wf (variableClass s) false) (fun _ => raw false b)
    (fun _ => NameTemplates.raw_wf _ _)
    (fun _ x hx => NameTemplates.raw_fresh (fun e => hw (e ▸ hx)) _ _)
  rw [subst_test,subst_test] at h
  rw [subst_test]
  exact (Stable.modal base Bool).eqv_fwd h

theorem stable (d : Op) (s : Mode) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
      Stable base (block W d s) := by
  obtain ⟨xs,h⟩ := stable_template (provable d s) 0
  refine ⟨xs,?_⟩
  intro W hW hxs
  have g := h W hxs
  rw [task,subst,cert_subst] at g
  cases d with
  | initial =>
    rw [subst_test] at g
    exact g
  | digit z b => exact (Stable.core base Bool).chain g (rewrap hW b _)

end SIT.VarCert
