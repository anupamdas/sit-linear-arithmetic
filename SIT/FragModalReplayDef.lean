import SIT.FragModalReplay
import SIT.FragDefFun

/-!
# Parameters for a first-level definition of replay

Only positive tests for the primitive predicates, including the graph
of the lift, are needed. Their parameters are kept fixed throughout
replay. We can assign any extra words to new variables without requiring
those words to be standard or definable without parameters.
-/
namespace SIT.FragDef
open FragBuss Semantics
variable {D : Type} {R : Ops D} {Γ : Ctx D} {i : Nat} {H : R.Models i}

def Ctx.addParam (Γ : Ctx D) (v : D) : Ctx D where
  X := Γ.X
  next := Γ.next + 1
  sat σ x := Γ.sat σ x ∧ σ Γ.next = v
  stable := by
    intro σ x h k hk u
    refine ⟨Γ.stable h.1 k (by omega) u,?_⟩
    rw [set_other (show Γ.next ≠ k by omega),h.2]

theorem Ctx.addExt (Γ : Ctx D) (v : D) : Ext (Γ.addParam v) Γ id :=
  ⟨Nat.le_succ _,fun h => h.1⟩

theorem Ctx.addSat {σ : Val D} {x : Γ.X} (h : Γ.sat σ x) (v : D) :
    (Γ.addParam v).sat (set σ Γ.next v) x :=
  ⟨Γ.stable h _ (Nat.le_refl _) _,set_self _ _ _⟩

theorem Num.param (Γ : Ctx D) (R : Ops D) (v : D) :
    Num R (Γ.addParam v) (fun _ => v) := by
  refine ⟨.var Γ.next,?_,fun _ _ h => h.2⟩
  intro j hj
  change Γ.next + 1 ≤ j at hj
  simp [Term.omits,show j ≠ Γ.next by omega]

/-- Assign the scale and raw parts of one extra word as parameters. -/
theorem Ctx.withWord {σ : Val D} {x : Γ.X} (h : Γ.sat σ x) (w : H.ring.Word)
    {Q : Prop}
    (k : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {τ : Val D} {y : Δ.X}, Δ.sat τ y → WNum H Δ (fun _ => w) → Q) : Q := by
  let g := Γ.addParam w.scale
  have e := g.addExt w.raw
  exact k ((Γ.addExt w.scale).comp e) (Ctx.addSat (Ctx.addSat h w.scale) w.raw)
    ⟨(Num.param Γ R w.scale).lift e,Num.param g R w.raw⟩

theorem Num.power (H : R.Models i) {u : Fn Γ} (hu : Num R Γ u) (k : Nat) :
    Num R Γ (fun x => FragModal.power H.ring (u x) k) := by
  induction k with
  | zero => exact Num.emb H Γ 1
  | succ _ ih => exact ih.rmul H hu

end SIT.FragDef

namespace SIT.FragModal
open FragBuss Semantics FragDef
variable {D : Type} {R : Ops D} {i : Nat} {T : Theory}

noncomputable def Model.ofBuss (H : R.Models i) (hb : R.graphs.Models T.axioms)
    (hi : FragCalc.Induction T.allowed R.graphs) : Model T :=
  ⟨D,R.graphs,H.ring,hb,hi⟩

namespace Replay
variable {H : R.Models i} {Γ Δ : Ctx D} {r : Δ.X → Γ.X}
    {L : Lines.Labels H.ring.Word} {f : H.ring.Word → H.ring.Word}

def TestSig (H : R.Models i) (Γ : Ctx D) (P : H.ring.Word → Prop) :=
  ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn H Δ},
    WNum H Δ a → Sig R Δ (fun x => P (a x))

structure LabelSig (H : R.Models i) (Γ : Ctx D) (L : Lines.Labels H.ring.Word) : Prop where
  impTag : WNum H Γ (fun _ => L.impTag)
  allTag : WNum H Γ (fun _ => L.allTag)
  form : TestSig H Γ L.form
  ax : TestSig H Γ L.ax
  name : TestSig H Γ L.name

def LiftSig (H : R.Models i) (Γ : Ctx D) (f : H.ring.Word → H.ring.Word) :=
  ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a b : WFn H Δ},
    WNum H Δ a → WNum H Δ b → Sig R Δ (fun x => f (a x) = b x)

theorem LabelSig.lift (hl : LabelSig H Γ L) (e : Ext Δ Γ r) : LabelSig H Δ L :=
  ⟨hl.impTag.lift e,hl.allTag.lift e,fun j => hl.form (e.comp j),
    fun j => hl.ax (e.comp j),fun j => hl.name (e.comp j)⟩

theorem LiftSig.lift (hf : LiftSig H Γ f) (e : Ext Δ Γ r) : LiftSig H Δ f :=
  fun j => hf (e.comp j)

theorem LabelSig.formula (hl : LabelSig H Γ L) {a : WFn H Γ} (ha : WNum H Γ a) :
    Sig R Γ (fun x => L.form (a x)) :=
  hl.form (r := id) ⟨Nat.le_refl _,fun h => h⟩ ha

theorem LabelSig.axiomAt (hl : LabelSig H Γ L) {a : WFn H Γ} (ha : WNum H Γ a) :
    Sig R Γ (fun x => L.ax (a x)) :=
  hl.ax (r := id) ⟨Nat.le_refl _,fun h => h⟩ ha

end Replay
end SIT.FragModal
