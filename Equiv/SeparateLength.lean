import Equiv.NoGeometric
import Rank.Embed
import Rank.FractionOrder
import Rank.InterpretField
import Rank.Ultra
import Rank.WinScale

/-! Functional sharp PIND does not suffice for totality of the specific
length graph used by the printed polynomial-induction calculus. -/

namespace SIT.Presentation
open Rank Rank.Engine Rank.Warp Rank.Gap.Check SIT.FragBuss Semantics Blocks
open FragLengthGraph FragPresentation
noncomputable section

def Missing {D : Type} (R : Ops D) : Prop :=
  ∃ x, ∀ σ, σ 2 = x → ¬R.graphs.sat σ lengthF

variable {m : Engine} [Wide m] {n : m.X}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} (V : Face A m.R)

omit [Wide m] in
def logGrid (hn : Large n) : Grid A where
  n := V.val n
  L := V.val (m.R.len n)
  R := 0
  key _ := False
  nl := V.lower.mpr (pos_iff.mp (lpos (by simpa using hn 0)))
  ln := V.ve.mpr (lle_self _)
  nZ := V.int _
  lZ := V.int _
  limit := V.limit _

theorem beyond (hn : Large n) : ¬Modest (V.val (m.R.len n)) (V.val n) := by
  rintro ⟨k,e⟩
  rw [← V.vn k,mul_comm,← V.times,V.ve] at e
  have g : 0 < m.R.len n := lpos (by simpa using hn 0)
  have f := win_small hn (k+1)
  rw [Nat.cast_succ,mul_add,mul_one] at f
  exact (not_lt.mpr (f.trans e)) (lt_add_of_pos_right _ g)

theorem missing_at (hn : Large n) : Missing (V.slim (logGrid V hn)).ops := by
  let G := logGrid V hn
  let U := V.slim G
  have w : U.mem (last2 n) := by
    have a : Bands.Holds G (V.val (last2 n+1)) := by
      rw [V.lift_edge (last2_is n)]
      exact Bands.Holds.pure G (V.int _) (.base _) (V.nn _)
    have b : U.mem (last2 n+1) := a
    have f : V.few G 1 := U.one
    rw [V.plus] at a
    simpa only [add_sub_cancel_right] using Bands.Holds.sub a f (V.nn _)
  let x : U.El := ⟨last2 n,w⟩
  refine ⟨x,?_⟩
  intro σ h r
  have q := V.slim_bound G σ r
  rw [← U.sound_length V.theory σ r,h] at q
  change Modest G.L (V.val (m.R.len (last2 n))) at q
  rw [((edge ..).mp (last2_is n)).1] at q
  exact beyond V hn q

theorem counterexample :
    ∃ (D : Type) (R : Ops D), R.Basic ∧ PInduction R ∧ Missing R := by
  obtain ⟨K,f,o,j,⟨b⟩⟩ := carrier_exists Ultra.model
  let V := b.face
  let G := logGrid V Ultra.large
  let U := V.slim G
  exact ⟨_,U.ops,U.basic V.theory.toBasic,U.pind V.theory (V.slim_lengths G),
    missing_at V Ultra.large⟩

theorem Missing.not_means {D : Type} {R : Ops D} (h : Missing R) :
    ¬Means R lengthF := by
  obtain ⟨x,hx⟩ := h
  let σ := set (fun _ => x) 3 (R.len x)
  exact fun e => hx σ rfl ((e σ).mpr rfl)

theorem Missing.not_base {D : Type} {R : Ops D} (h : Missing R) :
    ¬R.graphs.Models Blocks.base := by
  intro b
  letI : Nonempty D := ⟨R.zero⟩
  obtain ⟨Q,t,_,v⟩ := expand b length_fresh
  obtain ⟨x,hx⟩ := h
  let σ := set (fun _ => x) 3 (Q.len x)
  apply hx σ rfl
  rw [t]
  exact (v σ).mpr rfl

theorem pind_separation :
    ∃ (D : Type) (R : Ops D), R.Basic ∧ PInduction R ∧
      ¬Means R lengthF ∧ ¬RelModels R.graphs := by
  obtain ⟨D,R,b,h,u⟩ := counterexample
  exact ⟨D,R,b,h,u.not_means,fun v => u.not_base v.fixed⟩

end
end SIT.Presentation
