import Rank.TwinStock
/-! # Finite requirements for two checkers of the same proof words -/
namespace Rank.Joint

open SIT SIT.Semantics SIT.Form Blocks Blocks.Parser
open Rank.Gap Rank.Gap.Check
open Rank.Segmented (D)
noncomputable section

abbrev F := Flat.box .pind

structure Admissible (X Y : Fm → Prop) : Prop where
  thm : ∀ a, Proves S a → X a
  incl : ∀ a, X a → Y a
  closed : Closed Y

def FinitePair (X Y : Fm → Prop) :=
  ∀ pf nf pd nd : List Fm, (∀ a ∈ pf, X a) → (∀ a ∈ nf, ¬X a) →
    (∀ a ∈ pd, Y a) → (∀ a ∈ nd, ¬Y a) →
    ∃ (Z : Type) (_ : Nonempty Z) (M : Str Z), RelModels M ∧
      (∀ a ∈ pf, M.Valid (F a)) ∧ (∀ a ∈ nf, M.Valid (neg (F a))) ∧
      (∀ a ∈ pd, M.Valid (D a)) ∧ (∀ a ∈ nd, M.Valid (neg (D a)))

def matchFinite (X Y : Fm → Prop) :=
  ∀ ps gs fs : List Fm, (∀ a ∈ ps, Y a) → (∀ a ∈ gs, ¬X a) →
    (∀ a ∈ fs, ¬Y a) → (∀ a ∈ ps, a ∉ gs) →
    ∃ (Z : Type) (_ : Nonempty Z) (M : Str Z), RelModels M ∧
      (∀ a ∈ ps, M.Valid (F a)) ∧ (∀ a ∈ gs, M.Valid (neg (F a))) ∧
      (∀ a ∈ fs, M.Valid (neg (D a)))

def taut (j : ℕ) : Fm := imp (all j bot) (all j bot)
theorem taut_proof (j : ℕ) : Proves S (taut j) :=
  Blocks.complete (a := taut j) (by exact ⟨trivial,trivial⟩) (fun _ _ _ a => a)

def skip : Fm → ℕ
  | .imp (.imp (.all j _) _) _ => j+1
  | _ => 0

def away (l : List Fm) := (l.map skip).sum

theorem unused (a : Fm) (l : List Fm) : imp (taut (away l)) a ∉ l := by
  intro u
  have b : skip (imp (taut (away l)) a) ≤ away l := by
    generalize imp (taut (away l)) a = x at *
    induction l with
    | nil => cases u
    | cons h t ih =>
      rw [away,List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp u with rfl|u
      · exact Nat.le_add_right ..
      exact le_trans (ih u) (Nat.le_add_left ..)
  exact (Nat.not_succ_le_self (away l)) b

variable {X Y : Fm → Prop}

theorem extend (a : Admissible X Y) (f : matchFinite X Y) : FinitePair X Y := by
  intro pf nf pd nd p v q u
  let t := taut (away nf)
  let ps := pf ++ pd.map (imp t)
  have ok : ∀ b ∈ ps, Y b := by
    intro b hb
    rcases List.mem_append.mp hb with y | y
    · exact a.incl _ (p _ y)
    obtain ⟨c,e,rfl⟩ := List.mem_map.mp y
    have pr : Proves S (imp c (imp t c)) := ⟨[],.snoc .nil (.ax (.inl (.k _ _)))⟩
    exact a.closed.mp _ _ (a.closed.thm _ pr) (q _ e)
  have avoid : ∀ b ∈ ps, b ∉ nf := by
    intro b hb
    rcases List.mem_append.mp hb with y | y
    · exact fun h => v b h (p b y)
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp y
    exact unused c nf
  obtain ⟨Z,z,M,m,b,c,d⟩ := f ps nf nd ok v u avoid
  refine ⟨Z,z,M,m,fun i h => b i (List.mem_append_left _ h),c,?_,d⟩
  intro i h σ
  have r := b (imp t i) (List.mem_append_right _ (List.mem_map_of_mem h))
  exact sound m (Engine.laws.d2 t i) σ
    (sound m (Whole.flat_to_segmented _) σ (r σ))
    (sound m (Engine.laws.d1 t (taut_proof _)) σ)

end
end Rank.Joint

