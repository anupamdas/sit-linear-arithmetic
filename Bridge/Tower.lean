import Bridge.Nest

/-!
# Replay can target any fixed positive iterate of the interpretation

Directness is a theorem for arbitrary models with sharp induction. It
relates the actual test on *both* inputs to the polynomial-induction stream.
-/
namespace SIT.Sharp.Recast
open Semantics Form Words FragModal
noncomputable section

def Direct (t : SIT.Graph.Test) :=
  ∀ (m : World) (p a : m.D), TestAt t m.M p a ↔ proof m p a

variable {t : SIT.Graph.Test}

def Direct.first (e : Direct t) : View where
  core := Outside.zeroWorld
  project _ a := a.val
  inject _ := Subtype.ext
  number m n := (Blocks.Ground.coe m.std m.U m.zeroWorld.R.toStandard n).symm
  guard := Outside.guard
  wf := Outside.guard_wf
  fresh := Outside.guard_fresh
  sat := Outside.guard_sat
  checker := Outside.shift t
  verify m x y := by
    rw [m.test]
    constructor
    · rintro ⟨p,a,rfl,rfl,h⟩
      obtain ⟨u,v,hu,hv,h⟩ := (e m.zeroWorld p a).mp h
      exact ⟨u,v,congrArg Subtype.val hu,congrArg Subtype.val hv,h⟩
    · rintro ⟨p,a,rfl,rfl,h⟩
      exact ⟨_,_,rfl,rfl,(e m.zeroWorld p.code a.code).mpr ⟨_,_,rfl,rfl,h⟩⟩

def View.deeper (u : View) : View where
  core m := m.down.J
  project m a := (m.down.v a : m.U.El).val
  inject m _ _ e := m.down.inj (Subtype.ext e)
  number m n := by
    rw [← Blocks.Ground.coe m.std m.U m.down.std,View.number m.down n]
  guard l a := Outside.guard l (View.guard l a)
  wf l a h := Outside.guard_wf l _ (View.wf _ _ h)
  fresh l a i e h := Outside.guard_fresh l _ i e (View.fresh l a i e h)
  sat m l a h fr σ := by
    rw [m.guard_sat l _ (View.wf _ _ h) (fun j e => View.fresh l _ j e (fr j e))]
    constructor
    · rintro ⟨τ,e,w⟩
      obtain ⟨ρ,g,r⟩ := (View.sat m.down l a h fr τ).mp w
      exact ⟨ρ,fun i b => (congrArg Subtype.val (g i b)).trans (e i b),r⟩
    · rintro ⟨ρ,g,r⟩
      exact ⟨fun i => m.down.v (ρ i),g,(View.sat m.down l a h fr _).mpr ⟨ρ,fun _ _ => rfl,r⟩⟩
  checker := Outside.shift View.checker
  verify m x y := by
    rw [m.test]
    constructor
    · rintro ⟨p,a,rfl,rfl,h⟩
      obtain ⟨v,w,hv,hw,k⟩ := (View.verify m.down p a).mp h
      exact ⟨v,w,congrArg Subtype.val hv,congrArg Subtype.val hw,k⟩
    · rintro ⟨v,w,rfl,rfl,k⟩
      exact ⟨_,_,rfl,rfl,(View.verify m.down _ _).mpr ⟨v,w,rfl,rfl,k⟩⟩

def stages (t : SIT.Graph.Test) : Nat → SIT.Graph.Test
  | 0 => t
  | i+1 => Outside.shift (stages t i)

def Direct.vision (e : Direct t) : Nat → View
  | 0 => e.first
  | i+1 => (e.vision i).deeper

theorem Direct.vision_check (e : Direct t) (i : Nat) :
    (e.vision i).checker = stages t (i+1) := by
  induction i with
  | zero => rfl
  | succ i h => exact congrArg Outside.shift h

end
end SIT.Sharp.Recast

