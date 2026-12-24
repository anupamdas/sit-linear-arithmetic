import SIT.FragPositiveBlocks
import SIT.FragGBindCollect

/-! # Applying a guard proof block to a marked word in an arbitrary table prefix -/
namespace SIT.FragPositive.Replay
open FragBuss FragNode FragNode.Pass FragNode.GBind FragScan
open FragScan.Grammar (tallies)
noncomputable section
variable {i C : Nat} {W : List Nat} {hi : 1 ≤ i}

def GuardBlock (hi : 1 ≤ i) (W : List Nat) (C : Nat) :=
  ∀ {D : Type} {R : Ops D} (H : R.Models i) {t a q : H.ring.Word} {u : GBind.Tree}
    {ρ : Nat → H.ring.Word} {z : P → H.ring.Word},
    let m := words H hi
    invariant (m := m) i t q → u ∈ patterns → Valid (m := m) u ρ →
    Read (m := m) W t ρ a u z → ∀ r ∈ requests i, guarded r →
    needed (m := m) i (m.R.word [.all] ⋄ ρ 0 ⋄ m.R.word [.imp] ⋄ u.eval ρ ⋄ a) r →
    tallies.form m a → tallies.form m (u.eval ρ) →
    Gives (m := m) i C q (m.R.word [.all] ⋄ ρ 0 ⋄ m.R.word [.imp] ⋄ u.eval ρ ⋄ a)
      (pair W .all (z binderKey) (z tailKey)) r

theorem GuardBlock.apply (emit : GuardBlock hi W C)
    {D : Type} {R : Ops D} (H : R.Models i) (d : Nat) (n : D) (p : H.ring.Word) :
    ProduceAllRank i C W d (words H hi) n p := by
  intro t q x b y ht inv hx _ hm node r req ty need
  have gd : guarded r := by
    rcases ty with rfl | ⟨j,v,rfl⟩ <;> trivial
  obtain ⟨u,pat,ρ,a,v,w,z,rfl,valid,rfl,fa,hv,hw,hz,_,marked,rfl,ly,_⟩ :=
    GBind.get ht inv hx hm node r req gd need
  obtain ⟨f,rd,hv',_,_,ht'⟩ := collect ht pat valid hv hw hz marked ly
  have fg : tallies.form (words H hi) (u.eval ρ) :=
    Tree.kind (wf pat) (fun _ h => (valid.active h).1)
  have out := emit H inv pat valid rd r req gd need fa fg
  rwa [hv',ht'] at out

end
end SIT.FragPositive.Replay
