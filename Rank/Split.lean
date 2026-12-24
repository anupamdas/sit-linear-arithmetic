import Rank.WholeReduction
import Rank.Closure

/-!
# Failure of distribution and separation of the two algorithms below successor induction
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} 


open Blocks (S T Proves RelModels IsTrace FiniteSeparation)
open SIT.Form (bot imp)

/-- Two bounded algorithms on exactly the same word.
The second component witnesses a genuine distinction already at falsity. -/
theorem both (avoid : bot ∉ P) :
    ∃ (D : Type) (_ : Nonempty D) (M : Str D), RelModels M ∧
      M.Valid (Flat.consistency .pind) ∧ ∀ B ∈ P,
        M.Valid (Flat.box .pind B) ∧ M.Valid (box .pind B) := by
  obtain ⟨m,wide,w,z⟩ := Print.witness
  obtain ⟨v,h⟩ := shortest z
  obtain ⟨K,field,order,ring',⟨b⟩⟩ := carrier_exists m
  let V := b.face
  obtain ⟨J,s,proof⟩ := V.supply h.1 P
  let L := s.setting
  let G := L.grid P
  refine ⟨_,inferInstance,(V.domain G).ops.graphs,V.printed_model G,?_,?_⟩
  · exact fun σ e => avoid (V.flat_necessary (L.atlas P) (s.zone P) (B := bot) (σ := σ) e h.2)
  intro B k
  obtain ⟨y,t⟩ := proof B k
  exact ⟨L.admit_flat t k,L.admit_word t k⟩

theorem flat_trace : ∃ (D : Type) (_ : Nonempty D) (M : Str D),
    RelModels M ∧ IsTrace M (Flat.box .pind) (fun a => a ≠ bot) := by
  suffices FiniteSeparation (Flat.box .pind) (fun a => a ≠ bot) from this.trace (Blocks.B_wf _)
  intro P F pos neg
  obtain ⟨_,nh,M,t,c,p⟩ := whole_model (P := P) (fun z => pos _ z rfl)
  refine ⟨_,nh,M,t,p,?_⟩
  intro a u
  have e : a=bot := by exact Classical.byContradiction (neg _ u)
  subst a
  exact c

theorem flat_not_d2 {a : Fm} (n : a ≠ bot) :
    ¬ Proves S (imp (Flat.box .pind (imp a bot))
      (imp (Flat.box .pind a) (Flat.box .pind bot))) := by
  obtain ⟨_,⟨x⟩,M,t,g⟩ := flat_trace
  let σ := fun _ : ℕ => x
  intro h
  exact (g bot σ).mp (Blocks.sound t h σ
    ((g _ σ).mpr (by intro e; cases e)) ((g _ σ).mpr n)) rfl

theorem distinguish : ∃ (D : Type) (_ : Nonempty D) (M : Str D),
    RelModels M ∧ M.Valid (Flat.consistency .pind) ∧ M.Valid (box .pind bot) := by
  let a : Fm := Form.all 0 bot
  have n : bot ∉ [a,imp a bot] := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · unfold a Form.bot at h; cases h
    have d := List.mem_singleton.mp h
    unfold Form.bot at d; cases d
  obtain ⟨_,nh,M,t,c,p⟩ := both n
  exact ⟨_,nh,M,t,c, fun σ => Blocks.sound t (Engine.d2 a bot) σ
    ((p _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))).2 σ)
    ((p _ (List.mem_cons_self ..)).2 σ)⟩


end
end Rank.Face

