import Rank.OnAxioms

/-!
# A single standard cutoff handles all axiom lines, including induction
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


open FragLengthGraph (lengthF)
open Sharp (T0)
open Form (bot)

structure Room (p : Plan m) : Prop where
  guards : GuardRoom p lengthF
  basic : ∀ A ∈ T0.axioms, (word A).length ≤ p.keep
  ender : (word (bot : Fm)).length ≤ p.keep

theorem cutoff (s : List Fm) : ∃ n : ℕ, 4 ≤ n ∧ ∀ A ∈ s, (word A).length ≤ n := by
  induction s with
  | nil => exact ⟨4,le_rfl,by simp⟩
  | cons A s ih =>
    obtain ⟨n,u,g⟩ := ih
    refine ⟨max n (word A).length,u.trans (le_max_left _ _),?_⟩
    intro B h
    rcases List.mem_cons.mp h with rfl|v
    · exact le_max_right _ _
    exact (g B v).trans (le_max_left _ _)

theorem room_exists (r : m.X) (q : ∀ k : ℕ, (k:m.X) < r) :
    ∃ p : Plan m, p.r=r ∧ Room p := by
  obtain ⟨k,a,t⟩ := cutoff (lengthF :: FragPresentation.MSP.matrix lengthF :: bot :: T0.axioms)
  simp only [List.forall_mem_cons] at t
  let p : Plan m := ⟨r,q,k,a,100*(k+1),by omega⟩
  refine ⟨p,rfl,⟨?_,t.1,t.2.1⟩,t.2.2.2,t.2.2.1⟩
  change 100*((k:m.X)+1) ≤ ((100*(k+1):ℕ):m.X)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]

namespace Job

theorem paid_ax (h : Room D.p) (e : (lab m).ax x) (l : size x ≤ D.n) :
    D.Paid (D.p.U x) := by
  obtain ⟨_,g,c⟩ := Sharp.Recast.Axiom.tight_schemes
  rcases c (m := W0 m) e with ⟨A,a,rfl⟩|⟨s,b,ρ,u,v,rfl⟩
  · have t := D.p.fixed (h.basic A a)
    change D.Paid (D.p.U (std m A))
    rw [t]
    exact Paid.ax (D.fixed A) e
  exact paid_scheme h.guards (g s b).1 (g s b).2 u v l

end Job

end
end Rank.Warp

