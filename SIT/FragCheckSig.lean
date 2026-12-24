import SIT.FragCheckDef
import SIT.FragDefWord
import SIT.FragModalReplayDef

/-!
# Passing Hilbert axiom tests to the positive replay invariant

There are two routes. Two-sided tests allow immediate restriction to the
positive side. If only positive definitions of the grammar and matrices
are available, ordinary code-bounded witnesses already suffice for all
Hilbert schemes, since the grammar tests themselves never occur negatively.
-/

namespace SIT.FragDef
open FragBuss Semantics Words FragCheck.Pattern FragModal.Replay
open ModelSchema (Kind Expr Query extend axioms)

variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i}
  {Γ : Ctx D} {L : Lines.Labels H.ring.Word} {g : Syntax H.toGraphModel}

theorem LabelBoth.sig (hl : LabelBoth H Γ L) : LabelSig H Γ L :=
  ⟨hl.impTag,hl.allTag,
    fun {_ _} e {_} ha => (hl.form e ha).yes,
    fun {_ _} e {_} ha => (hl.ax e ha).yes,
    fun {_ _} e {_} ha => (hl.name e ha).yes⟩

theorem sig_kind (form : TestSig H Γ g.form) (name : TestSig H Γ g.name)
    (matrix : TestSig H Γ g.matrix) (k : Kind) : TestSig H Γ (test g k) := by
  cases k with
  | name => exact name
  | form => exact form
  | matrix => exact matrix

theorem sig_run (hi : 1 ≤ i)
    (form : TestSig H Γ g.form) (name : TestSig H Γ g.name) (matrix : TestSig H Γ g.matrix)
    {Δ : Ctx D} {r : Δ.X → Γ.X} (e : Ext Δ Γ r)
    {w : WFn H Δ} (hw : WNum H Δ w)
    {ρ : Δ.X → Nat → H.ring.Word} (hρ : ∀ j, WNum H Δ (fun x => ρ x j))
    (q : Query) :
    Sig R Δ (fun x => run (positive hi) g (w x) (ρ x) q) := by
  induction q generalizing Δ with
  | bind k p ih =>
    refine (hw.code.exWord H hi (F := fun x a => R.le a.code (w x).code ∧
      test g k a ∧ run (positive hi) g (w x) (extend (ρ x) a) p) ?_).congr ?_
    · intro Θ s f a ha
      refine (ha.code.le (hw.lift f).code).yes.and
        ((sig_kind (g := g) form name matrix k (e.comp f) ha).and ?_)
      apply ih (e.comp f) (hw.lift f)
      intro j
      cases j with
      | zero => exact ha
      | succ j => exact (hρ j).lift f
    · intro x
      rw [run]
      constructor
      · rintro ⟨a,_,h⟩
        exact ⟨a,h⟩
      · rintro ⟨a,h,k,t⟩
        exact ⟨a,H.ring.trans a.scale_le_code h,h,k,t⟩
  | either p q ip iq => exact (ip e hw hρ).or (iq e hw hρ)
  | both p q ip iq => exact (ip e hw hρ).and (iq e hw hρ)
  | matchWord t => exact ((WNum.expr hi hρ t).eq hw).yes
  | different u v => exact ((hρ u).eq (hρ v)).no
  | basic => exact (hw.base (graphFragment i).axioms).yes

theorem sig_labels (hi : 1 ≤ i)
    (form : TestSig H Γ g.form) (name : TestSig H Γ g.name) (matrix : TestSig H Γ g.matrix) :
    LabelSig H Γ (g.labels (positive hi)) := by
  refine ⟨WNum.word H Γ [.imp],WNum.word H Γ [.all],form,?_,name⟩
  intro Δ r e w hw
  exact sig_run (g := g) hi form name matrix e hw
    (ρ := fun _ _ => H.ring.word []) (fun _ => WNum.word H Δ []) axioms

end SIT.FragDef
