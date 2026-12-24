import Bridge.Mixed

/-!
# The ordinary derivability conditions on each fixed internal segment

Positive introspection for the interpreted box is an application of
mixed replay, performed inside the very same interpreted segment.
-/
namespace SIT.Sharp.Recast
open Semantics Form Words FragModal
open _root_.Blocks (B B_wf Proves S T Con sit d3 G G_wf)
noncomputable section
variable {t : SIT.Graph.Test} {i : Nat}

theorem Outside.descend (m : Outside) (σ : Val m.D) (t : SIT.Graph.Test) (i : Nat) :
    ∃ (w : World) (τ : Val w.D), ∀ a : Fm,
      m.M.sat σ (B (stages t (i+1)) a) ↔ w.M.sat τ (B t a) := by
  induction i generalizing m with
  | zero => exact ⟨m.zeroWorld,fun _ => m.down.O.zero,fun a => m.boxed t a σ _⟩
  | succ i ih =>
    let ρ : Val m.down.D := fun _ => m.down.O.zero
    obtain ⟨w,τ,e⟩ := ih m.down ρ
    exact ⟨w,τ,fun a => (m.boxed _ a σ ρ).trans (e a)⟩

structure Modal (u : SIT.Graph.Test) : Prop where
  d1 : ∀ a, a.WF → Proves S a → Proves S (B u a)
  d2 : ∀ a c, Proves S (imp (B u (imp a c)) (imp (B u a) (B u c)))
  lift : ∀ a, Proves S (d3 (B u) a)

theorem Direct.modal (e : Direct t) (n : Blocks.Necessitation t) (i : Nat) :
    Modal (stages t (i+1)) := by
  constructor
  · intro a hw hp
    apply Derive.source
    apply (equivalent (B_wf _ _)).mpr
    intro m σ
    obtain ⟨w,τ,eq⟩ := m.descend σ t i
    exact (eq a).mpr (Blocks.box_valid w.h τ a (n a hw hp))
  · intro a c
    apply Derive.source
    let u := stages t (i+1)
    apply (equivalent (A := imp (B u (imp a c)) (imp (B u a) (B u c)))
      ⟨B_wf _ _,B_wf _ _,B_wf _ _⟩).mpr
    intro m σ h k
    obtain ⟨w,τ,eq⟩ := m.descend σ t i
    exact (eq c).mpr (Blocks.distribution_valid e.distribution w.h τ a c
      ((eq _).mp h) ((eq _).mp k))
  · intro a
    apply Derive.source
    apply (equivalent (A := d3 (B (stages t (i+1))) a) ⟨B_wf _ _,B_wf _ _⟩).mpr
    intro m σ h
    obtain ⟨w,τ,eq⟩ := m.descend σ t i
    have r := (World.equivalent (A := imp (B t a) (B t (B (stages t (i+1)) a)))
      ⟨B_wf _ _,B_wf _ _⟩).mp (e.iterate i a) w τ
    exact (eq _).mpr (r ((eq _).mp h))

theorem Modal.clash (l : Modal t) : Proves S (imp (B t (G t)) (B t bot)) := by
  have w : (imp (G t) (imp (B t (G t)) bot)).WF := ⟨G_wf _,B_wf _ _,trivial⟩
  have p := l.d1 _ w (Blocks.complete w fun _ h σ => (Blocks.sound h (Blocks.diagonal_S t) σ).mp)
  apply Blocks.complete (a := imp (B t (G t)) (B t bot)) ⟨B_wf _ _,B_wf _ _⟩
  intro D _ M h σ g
  exact Blocks.sound h (l.d2 (B t (G t)) bot) σ
    (Blocks.sound h (l.d2 (G t) (imp (B t (G t)) bot)) σ (Blocks.sound h p σ) g)
    (Blocks.sound h (l.lift (G t)) σ g)

theorem Modal.internal (l : Modal t) : Proves S (sit (B t)) := by
  have w : (imp (Blocks.Con (B t)) (G t)).WF := ⟨B_wf _ _,G_wf _⟩
  have p := l.d1 _ w (Blocks.complete w fun _ h σ c =>
    (Blocks.sound h (Blocks.diagonal_S t) σ).mpr fun z => (c (Blocks.sound h l.clash σ z)).elim)
  apply Blocks.complete (Blocks.sit_wf t)
  intro D _ M h σ c u
  exact c (Blocks.sound h l.clash σ
    (Blocks.sound h (l.d2 (Blocks.Con (B t)) (G t)) σ (Blocks.sound h p σ) u))

theorem Modal.refutation (l : Modal t) :
    ∃ m : Outside, m.M.Valid (B t bot) := by
  apply Classical.byContradiction
  intro h
  have hw : (Blocks.Con (B t)).WF := B_wf t bot
  have hc : Proves S (Blocks.Con (B t)) := by
    apply Derive.source
    apply (equivalent hw).mpr
    intro m σ k
    exact h ⟨m,fun τ => (sat_box m.std t bot τ).mpr ((sat_box m.std t bot σ).mp k)⟩
  let σ : Val Nat := fun _ => 0
  exact Blocks.sound Blocks.standard_models l.internal σ
    (Blocks.sound Blocks.standard_models hc σ) (Blocks.sound Blocks.standard_models (l.d1 _ hw hc) σ)

end
end SIT.Sharp.Recast

