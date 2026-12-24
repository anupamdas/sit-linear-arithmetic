import SIT.FragModalLift
import SIT.FragModalReplayLiteral
import SIT.FragTableBuild
import SIT.FragCalcLibrary

/-!
# From local table and template obligations to the internal theorem

This is a conditional reduction for the ordinary calculus. It states
explicitly which semantic and local conditions are required. In particular
it does not identify a graph reduct of the hierarchy with the full
functional theory. An expansion is required in the direction that sends
*every* model of the target theory to a first-level functional model.

The two inductions producing the actual table and the actual replayed
Hilbert proof are discharged here. The terminal proof and the standard
exponent are fixed before choosing any input or model.
-/
namespace SIT.FragModal
open FragBuss Semantics FragDef Words Form Graph Fixed

def Expansion (T : Theory) : Prop :=
  ∀ m : Model T, ∃ R : Ops m.D, R.Models 1 ∧ R.graphs = m.M

namespace Replay

/-- The tree, table schema and lift template are fixed. The two local
growth exponents bound a table step and a replay step respectively. -/
structure Plan where
  tree : FragTable.Tree
  spec : FragTable.Spec
  lift : Form Unit
  depth : Nat
  rowCost : Nat
  budget : Nat
  lineCost : Nat
  enough : FragTable.degree depth rowCost ≤ budget

variable {D : Type} {R : Ops D} {H : R.Models 1}
    {T : Theory} {pos : T.Positive} {L : Family T}
    {base : R.graphs.Models T.axioms} {schema : FragCalc.Induction T.allowed R.graphs}
    {A U : Fm} {P : Plan}

def tableModel (H : R.Models 1) : FragTable.Model := ⟨_,_,H⟩


noncomputable def Plan.fill (P : Plan) (H : R.Models 1) (b : H.ring.Word) :=
  Model.print (m := H.toGraphModel) (positive (Nat.le_refl 1)) (fun _ => b) P.lift

noncomputable def Plan.lifted (P : Plan) (H : R.Models 1) (t a : H.ring.Word) :=
  P.fill H (value (stream H (Nat.le_refl 1)) t a)

noncomputable def Plan.cap (P : Plan) (H : R.Models 1) (p : H.ring.Word) :=
  power H.ring p.scale P.budget

/-- Tests and one-key extension are required independently of the
chronological replay. The last field asks for local line templates
and the fixed interpretation of a final table entry. -/
structure Local (P : Plan) (H : R.Models 1)
    (base : R.graphs.Models T.axioms) (schema : FragCalc.Induction T.allowed R.graphs)
    (pos : T.Positive) (L : Family T) (A U : Fm) (p : H.ring.Word) : Prop where
  children : P.tree.Defined (tableModel H)
  tests : P.spec.Defined (tableModel H)
  labels : ∃ (Γ : Ctx D) (σ : Val D) (x : Γ.X), Γ.sat σ x ∧ LabelSig H Γ (L (Model.ofBuss (T := T) H base schema))
  init : P.spec.aux (tableModel H) (P.cap H p) p (stream H (Nat.le_refl 1)).empty (stream H (Nat.le_refl 1)).empty
  next : FragTable.LocalStep P.tree P.depth P.rowCost P.spec (tableModel H) (P.cap H p) p
  extract : ∀ t s, (stream H (Nat.le_refl 1)).checked (P.spec.row (tableModel H) (P.cap H p) p) t →
    (∀ a, P.tree.marked (tableModel H) (P.cap H p) p (P.depth+1) a ↔ ∃ b, (stream H (Nat.le_refl 1)).lookup t a b) →
    P.spec.aux (tableModel H) (P.cap H p) p t s →
    Good (m := (Model.ofBuss (T := T) H base schema)) pos (L (Model.ofBuss (T := T) H base schema)) s ∧
    Templates (m := (Model.ofBuss (T := T) H base schema)) pos (L (Model.ofBuss (T := T) H base schema)) (P.lifted H t) P.lineCost p s ∧
    (∀ b, (stream H (Nat.le_refl 1)).lookup t (H.ring.word (word A)) b → P.fill H b = H.ring.word (word U))

theorem Local.ready {p : H.ring.Word} (h : Local P H base schema pos L A U p)
    (src : Accept pos L (Model.ofBuss (T := T) H base schema) p A) :
    Ready H base schema pos (L (Model.ofBuss (T := T) H base schema)) A U P.budget P.lineCost p := by
  have cap : (tableModel H).M.le (FragTable.cap P.depth P.rowCost (tableModel H) p) (P.cap H p) :=
    power_le_power (m := (Model.ofBuss (T := T) H base schema)) p P.enough
  obtain ⟨t,_,s,hs,checked,keys,aux⟩ :=
    FragTable.build h.children h.tests cap h.init h.next
  obtain ⟨initial,templates,last⟩ := h.extract t s checked keys aux
  obtain ⟨Γ,σ,x,hx,hl⟩ := h.labels
  apply Ctx.withWord (H := H) hx t
  intro Δ ρ e τ y hy ht
  refine ⟨Δ,τ,y,P.lifted H t,s,hy,hl.lift e,
    LiftSig.tablePrint (Nat.le_refl 1) ht checked.2.1 P.lift,templates,initial,hs,?_⟩
  have line := (stream H (Nat.le_refl 1)).accept_member _ src
  have mark := P.tree.marked_root (m := (tableModel H)) (P.cap H p) (P.depth+1) line
  obtain ⟨b,hb⟩ := (keys _).mp mark
  refine Eq.trans (congrArg (P.fill H) (value_of_lookup (stream H (Nat.le_refl 1)) checked.2.1 hb)) ?_
  exact last b hb

def LocalData (P : Plan) (pos : T.Positive) (L : Family T) (A U : Fm) :=
  ∀ {D : Type} {R : Ops D} (H : R.Models 1)
    (base : R.graphs.Models T.axioms) (schema : FragCalc.Induction T.allowed R.graphs)
    (p : H.ring.Word), Accept pos L (Model.ofBuss (T := T) H base schema) p A → Local P H base schema pos L A U p

variable {t : Test}

/-- Unconditional in the two construction inductions. The hypotheses
are the indicated model expansion, checker semantics and local data. -/
theorem polynomial (expansion : Expansion T) (reads : Reads pos t L)
    (anchors : Agrees L) (localData : LocalData P pos L A U)
    (tail : T.Proves (imp U ((withChecker t).box A))) :
    ∃ d, T.Proves (UniformB.replaySentence t A d) := by
  obtain ⟨d,all⟩ := fixed_poly pos A tail P.budget P.lineCost
  refine ⟨d,(proves_iff T (UniformB.replaySentence_wf t A d)).mpr ?_⟩
  intro m
  obtain ⟨R,H,eq⟩ := expansion m
  have hb : R.graphs.Models T.axioms := eq.symm ▸ m.hb
  have hi : FragCalc.Induction T.allowed R.graphs := eq.symm ▸ m.hi
  let u := Model.ofBuss (T := T) H hb hi
  rw [← eq]
  intro σ
  apply (sat_replay t H.ring A d σ).mpr
  intro n h
  obtain ⟨p,rfl,src⟩ := (reads.certified_iff u n A).mp h
  obtain ⟨q,bq,hq⟩ := all H (Nat.le_refl 1) hb hi (anchors u) src
    ((localData H hb hi p src).ready src)
  exact ⟨q.code,bq,(reads.certified_iff u q.code _).mpr ⟨q,rfl,hq⟩⟩

theorem d3 (expansion : Expansion T) (reads : Reads pos t L)
    (anchors : Agrees L) (localData : LocalData P pos L A U)
    (tail : T.Proves (imp U ((withChecker t).box A))) :
    T.Proves (imp ((withChecker t).box A) ((withChecker t).box ((withChecker t).box A))) := by
  obtain ⟨d,pr⟩ := polynomial expansion reads anchors localData tail
  exact (reads.d3_iff A).mpr (((reads.polynomial_iff A d).mp pr).replay)

theorem sit (expansion : Expansion T) (reads : Reads pos t L)
    (anchors : Agrees L) (localData : LocalData P pos L (withChecker t).G U)
    (tail : T.Proves (imp U ((withChecker t).box (withChecker t).G))) :
    T.Proves (imp (withChecker t).Con (neg ((withChecker t).box (withChecker t).Con))) :=
  sit_of_laws T t (fun h => reads.d1 anchors h) (reads.d2 anchors)
    (d3 expansion reads anchors localData tail)

end Replay
end SIT.FragModal
