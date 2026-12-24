import Bridge.Tower
import Bridge.Linear

/-!
# Explicit mixed derivability

The outer assertions always use the original test. The linear construction
is invoked only in a model of the successor-induction theory.
-/
namespace SIT.Sharp.Recast
open Semantics Form Words FragModal
open _root_.Blocks (B B_wf Proves S T)
noncomputable section
variable {t : SIT.Graph.Test}

theorem Direct.sat (e : Direct t) (m : World) (a : Fm) (σ : Val m.D) :
    m.M.sat σ (B t a) ↔ Ordinary.Proves m (m.R.word (word a)) := by
  rw [sat_box m.R.toStandard]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨u,_,s⟩ := (ordinary.at_formula (L := labels) m p a).mp ((e m _ _).mp h)
    exact ⟨u,s⟩
  · rintro ⟨u,s⟩
    exact ⟨u.code,(e m _ _).mpr ((ordinary.at_formula (L := labels) m u.code a).mpr ⟨_,rfl,s⟩)⟩

theorem Direct.distribution (e : Direct t) : Blocks.Distribution t := by
  intro a c
  apply (World.equivalent (A := imp (B t (imp a c)) (imp (B t a) (B t c)))
    ⟨B_wf _ _,B_wf _ _,B_wf _ _⟩).mpr
  intro m σ
  rw [Str.sat,Str.sat,e.sat,e.sat,e.sat]
  rintro ⟨p,hp⟩ ⟨q,hq⟩
  rw [Blocks.Polynomial.word_imp m.R m.ind (anchor m)] at hp
  exact ⟨_,m.stream.accept_mp _ hp hq
    (((anchor m).form (m.R.word_code _)).mpr ⟨c,rfl⟩) (FragWord.word_clean m.R m.ind c)⟩

theorem Direct.iterate (e : Direct t) (i : Nat) (a : Fm) :
    Proves (T 0) (imp (B t a) (B t (B (stages t (i+1)) a))) := by
  letI v := e.vision i
  rw [← e.vision_check i]
  obtain ⟨_,z⟩ := Ordinary.linear a
  apply (World.equivalent (A := imp (B t a) (B t (B v.checker a)))
    ⟨B_wf _ _,B_wf _ _⟩).mpr
  intro m σ
  rw [Str.sat,e.sat,e.sat]
  rintro ⟨w,h⟩
  obtain ⟨q,_,r⟩ := z m w h
  exact ⟨q,r⟩

theorem weaken_shift (t : SIT.Graph.Test) (a : Fm) :
    Proves S (imp (B (stages t 1) a) (Blocks.Cut.JBox t a)) := by
  apply Derive.source
  apply (equivalent (A := imp (B (stages t 1) a) (Blocks.Cut.JBox t a))
    ⟨B_wf _ _,B_wf _ _⟩).mpr
  intro m σ
  let τ : Val m.down.D := fun _ => m.down.O.zero
  exact fun h => (Blocks.Cut.jbox_iff m.h m.poly m.hl _ _ σ τ).mpr ((m.boxed t a σ τ).mp h)

theorem Direct.mixed (e : Direct t) (n : Blocks.Necessitation t) (a : Fm) :
    Blocks.MixedAt t a := by
  apply (World.equivalent (A := imp (B t a) (B t (Blocks.Cut.JBox t a)))
    ⟨B_wf _ _,B_wf _ _⟩).mpr
  intro m σ h
  have step := (World.equivalent (A := imp (B t a) (B t (B (stages t 1) a)))
    ⟨B_wf _ _,B_wf _ _⟩).mp (e.iterate 0 a) m σ h
  exact Blocks.distribution_valid e.distribution m.h σ (B (stages t 1) a) (Blocks.Cut.JBox t a)
    (Blocks.box_valid m.h σ _ (n _ ⟨B_wf _ _,B_wf _ _⟩ (weaken_shift t a))) step

end
end SIT.Sharp.Recast

