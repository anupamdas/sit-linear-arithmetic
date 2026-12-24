import Rank.WholeReduction
import Rank.Unshared
import Rank.TrimReplay

/-!
# From a logarithmic gap to the segmented checker

Both scales are evaluated in the very same ambient model. For any
ordinary refutation of size N whose bit length is at most c*s, the
sparse-model extraction bound k*len(N) is at most (k*c)*s. Uniform
absence of proofs at each standard multiple of s thus supplies the
gap required by the original segmented checker.
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain
open Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
noncomputable section

def ObstructionReady : Prop :=
  ∀ Δ, Blocks.Closed Δ → ∀ ps fs : List Fm, (∀ a ∈ ps, Δ a) → (∀ a ∈ fs, ¬Δ a) →
    ∃ (m : Engine) (_ : Engine.Wide m) (s : m.X), Large s ∧
      (∃ w : T m, Tiny s (size w) ∧ refutes w) ∧
      ∀ (K : ℕ) (a : Fm), a ∈ fs → ∀ w : T m,
        From (halfRating (level m)) ps w (Warp.std m a) → ¬size w ≤ (K:m.X)*s

variable {m : Engine} [Engine.Wide m] {s n x : m.X}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K}

omit [Engine.Wide m] in
theorem modest_bound (V : Face A m.R) (h : Tiny s n)
    (u : Modest (V.val (m.R.len n)) (V.val x)) : ∃ k : ℕ, x ≤ (k:m.X)*s := by
  obtain ⟨c,b⟩ := h
  obtain ⟨k,g⟩ := u
  rw [← V.vn,← V.times,V.ve] at g
  refine ⟨k*c,g.trans ((mul_le_mul_of_nonneg_left b (Engine.nn _)).trans_eq ?_)⟩
  rw [Nat.cast_mul,mul_assoc,mul_comm s]

theorem ObstructionReady.supply (g : ObstructionReady) :
    ∀ Δ, Blocks.Closed Δ → Face.OrdinarySupply Δ := by
  intro Δ closed ps fs pos neg
  obtain ⟨m,wide,s,_,⟨w,h,z⟩,obstruct⟩ := g Δ closed ps fs pos neg
  obtain ⟨K,field,order,ring',⟨b⟩⟩ := carrier_exists m
  let V := b.face
  obtain ⟨J,d,issued⟩ := V.supply z ps
  refine ⟨K,field,order,ring',_,m,V,size w,J,d.setting,d.zone ps,?_,issued⟩
  intro a ha v proof small
  obtain ⟨k,l⟩ := modest_bound V h small
  exact obstruct k a ha v proof l

end
end Rank.Gap.Check
