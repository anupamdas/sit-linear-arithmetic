import SIT.NodeRead
import SIT.NodeTruth
import SIT.BodyTyped
import SIT.LiftSetup
import SIT.ReplayBlocks

/-!
# Reduction to the certificate proof and the three remaining blocks

The first bounded construction supplies the exact table, its entry
types, size bounds and the literal description of the conclusion. The
second induction uses this same table for its lift. The only part
of this composition left as a hypothesis is a bounded certificate
proof supporting the local rule blocks.
-/

namespace SIT.NodeLayout
open Semantics Scan Words OrdinaryH UniformB
open Scan.Grammar (counts)
open Param (Model)
open SIT.WordReplay
open Arithmetic (base)

variable {W : List Nat} {k C D : Nat} {m : Model} {p t q a b : m.R.Word} {A : Fm}

noncomputable def storage (W : List Nat) (k : Nat) (p : m.R.Word) :=
  power m p.scale (degree W k)

structure AtCap (W : List Nat) (k : Nat) (p t : m.R.Word) (n : m.D) : Prop where
  size : m.M.le t.scale n
  checked : (m.R.stream m.ind).checked (fun r => (layout W).row counts m n r k p) t
  full : ∀ a, counts.markGrammar.tree.marked m n p (k+1) a ↔
    ∃ b, (m.R.stream m.ind).lookup t a b

structure Data (W : List Nat) (k : Nat) (A : Fm) (p t : m.R.Word) : Prop where
  source : (m.R.stream m.ind).accept (labels m) p (m.R.word (word A))
  atCap : ∃ n, AtCap W k p t n
  forms : ∀ a b, (m.R.stream m.ind).lookup t a b → counts.form m b

noncomputable def Data.cap (h : Data W k A p t) : m.D := h.atCap.choose

theorem Data.size (h : Data W k A p t) : m.M.le t.scale h.cap :=
  h.atCap.choose_spec.size

theorem Data.checked (h : Data W k A p t) :
    (m.R.stream m.ind).checked (fun r => (layout W).row counts m h.cap r k p) t :=
  h.atCap.choose_spec.checked

theorem Data.full (h : Data W k A p t) :
    ∀ a, counts.markGrammar.tree.marked m h.cap p (k+1) a ↔
      ∃ b, (m.R.stream m.ind).lookup t a b :=
  h.atCap.choose_spec.full

theorem data_exists (W : List Nat) (k : Nat)
    (h : (m.R.stream m.ind).accept (labels m) p (m.R.word (word A))) :
    ∃ t, Data W k A p t := by
  have form : ∀ a, (m.R.stream m.ind).member p a → counts.form m a :=
    fun a ⟨r,hr⟩ => (h.1.2 r a hr).1
  obtain ⟨t,ht,hr,hf,he⟩ := construct W k form
    ((m.R.stream m.ind).accept_member _ h) (m.R.refl _)
  exact ⟨t,h,⟨storage W k p,ht,hr,hf⟩,he⟩

theorem Data.last (h : Data W k A p t) (hk : A.len ≤ k) :
    (m.R.stream m.ind).lookup t (m.R.word (word A)) (m.R.word (word (desc W A))) :=
  final_lookup h.checked h.full A hk ((m.R.stream m.ind).accept_member _ h.source)

theorem Data.entry (h : Data W k A p t) (ha : (m.R.stream m.ind).member p a) :
    ∃ b, (m.R.stream m.ind).lookup t a b :=
  (h.full a).mp (counts.markGrammar.tree.marked_root h.cap _ ha)

theorem Data.entry_cost (h : Data W k A p t) (hb : (m.R.stream m.ind).lookup t a b) :
    m.M.le b.scale (power m a.scale (layout W).cost) := by
  obtain ⟨r,hr⟩ := hb
  obtain ⟨_,_,_,rfl,e⟩ := h.checked.2.2 r a b hr
  exact e

theorem Data.node (h : Data W k A p t) (ha : (m.R.stream m.ind).member p a)
    (hb : (m.R.stream m.ind).lookup t a b) :
    (layout W).node counts m h.cap t a b :=
  BodyPass.Layout.node_at h.checked hb
    (counts.markGrammar.tree.marked_root h.cap k ha) (Nat.le_refl k)

theorem Data.setup (h : Data W k A p t) (hk : A.len ≤ k) (hq : Good (labels m) q)
    (le : m.M.le q.scale (power m p.scale D)) (steps : Blocks C p q t) :
    Nonempty (Setup labels ((layout W).cost+C+overhead checker) D A
      (star checker (desc W A)) m p) := by
  have raised : Blocks ((layout W).cost+C+overhead checker) p q t := {
    ax _ _ ha hx e g := (steps.ax _ _ ha hx e g).raise (by omega)
    gen _ _ _ _ ha hv hb eq e g hs := (steps.gen _ _ _ _ ha hv hb eq e g hs).raise (by omega)
    attach _ _ _ hi ha hb e g hs := (steps.attach _ _ _ hi ha hb e g hs).raise (by omega) }
  apply prepare hq (m.R.trans le (power_mono (scale_factor p) _)) h.checked.2.1 (h.last hk)
  apply raised.templates h.source.1 h.checked.2.1
  intro a ha
  obtain ⟨b,hb⟩ := h.entry ha
  have l : m.M.le a.scale (ModelMark.weight m a) :=
    (Inside.left a (m.R.stream m.ind).sep).le
  exact ⟨b,hb,h.forms a b hb,m.R.trans (h.entry_cost hb)
    (m.R.trans (power_le_power a (Nat.le_add_right _ C)) (power_mono l _))⟩

def Certified (W : List Nat) (k : Nat) (A : Fm) (C D : Nat) :=
  ∀ (m : Model) (p t : m.R.Word), Data W k A p t →
    ∃ q : m.R.Word, Good (labels m) q ∧ m.M.le q.scale (power m p.scale D) ∧ Blocks C p q t

theorem Certified.prepared (h : Certified W k A C D) (hk : A.len ≤ k) :
    Prepared labels ((layout W).cost+C+overhead checker) D A (star checker (desc W A)) := by
  intro m p src
  obtain ⟨t,ht⟩ := data_exists W k src
  obtain ⟨q,hq,le,steps⟩ := h m p t ht
  exact ht.setup hk hq le steps

theorem Certified.bounded (h : Certified W k A C D) (hk : A.len ≤ k) (hw : 0 ∉ W) :
    ∃ j, Provable base (replaySentence checker A j) :=
  SIT.WordReplay.sentence reads anchors (h.prepared hk) (reads.last_imp (describes hw A))

theorem Certified.d3 (h : Certified W k A C D) (hk : A.len ≤ k) (hw : 0 ∉ W) :
    Provable base (Form.imp (theory.box A) (theory.box (theory.box A))) := by
  obtain ⟨j,hj⟩ := h.bounded hk hw
  exact (d3_iff A).mpr ((bounded_iff A j).mp hj).replay

theorem Certified.sit (h : Certified W k theory.G C D) (hk : theory.G.len ≤ k) (hw : 0 ∉ W) :
    Provable base (Form.imp theory.Con (Form.neg (theory.box theory.Con))) :=
  SIT.WordReplay.sit reads anchors (h.prepared hk) (reads.last_imp (describes hw theory.G))

end SIT.NodeLayout
