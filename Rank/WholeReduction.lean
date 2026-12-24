import Rank.WholeCross
import Rank.WholeDeny
import Rank.ExactPages

/-!
# A countermodel with a shortest ambient refutation and arbitrary positive requests
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} 


open Blocks (S T Proves RelModels)

theorem supply [Engine.Wide m] {v : Text (level m)} (z : refutes v) (P : List Fm) :
    ∃ J : Sheet m, V.Sized J (size v) 4 ∧
    ∀ B ∈ P, ∃ w : Text (level m), J.Issued B w := by
  have t : Unlimited (V.val (size v)) := by
    intro k
    rw [← V.vn,V.vt]
    exact unbounded z k
  obtain ⟨J,s,_,first⟩ := V.coordinates t 4 1 (by decide) Warp.firstDigit
  have hp : Warp.Large J.part := V.large_num s.setting.unlimited
  obtain ⟨k,y⟩ := Warp.together z (r := J.page) (fun i => (hp i).trans s.pages) P
  let L := {J with depth := Warp.depth k}
  have a := s.setting.ready
  have ready : L.Ready := ⟨a.big,a.key,a.groups,a.pages,a.phase,by
    change 0 < Warp.depth k
    unfold Warp.depth
    omega, a.strict⟩
  have d : V.Landscape L := ⟨ready,s.setting.huge,s.setting.exact_log⟩
  have b : V.Sized L (size v) 4 :=
    ⟨d,fun P => ⟨(s.zone P).len,(s.zone P).big,(s.zone P).cut⟩,s.space,s.pages⟩
  have ph : Warp.Phase L k := ⟨ready,hp,s.pages,rfl,first⟩
  exact ⟨L,b,fun A g => ph.issue (unbounded z) s.space (y A g)⟩

theorem whole_model (avoid : Form.bot ∉ P) :
    ∃ (D : Type) (_ : Nonempty D) (M : Str D), RelModels M ∧
      M.Valid (Flat.consistency .pind) ∧ ∀ B ∈ P, M.Valid (Flat.box .pind B) := by
  obtain ⟨m,wide,w,z⟩ := Print.witness
  obtain ⟨v,h⟩ := shortest z
  obtain ⟨K,field,order,ring',⟨b⟩⟩ := carrier_exists m
  let V := b.face
  obtain ⟨J,s,proof⟩ := V.supply h.1 P
  let L := s.setting
  let G := L.grid P
  refine ⟨_,inferInstance,(V.domain G).ops.graphs,V.printed_model G,?_,?_⟩
  · exact fun σ e => avoid (V.flat_necessary (L.atlas P) (s.zone P) (B := Form.bot) (σ := σ) e h.2)
  intro B k
  obtain ⟨y,t⟩ := proof B k
  exact L.admit_flat t k

private theorem not_bot (t : SIT.Graph.Test) : Form.bot ∉ [Blocks.Con (Blocks.B t)] := by
  rw [List.mem_singleton]
  intro h
  cases h

theorem whole_counter :
    ∃ (D : Type) (_ : Nonempty D) (M : Str D), RelModels M ∧
      M.Valid (Flat.consistency .pind) ∧ M.Valid (Flat.box .pind (Flat.consistency .pind)) := by
  obtain ⟨X,b,M,t,c,p⟩ := whole_model (not_bot (Flat.printed .pind))
  exact ⟨X,b,M,t,c,p _ (List.mem_singleton_self _)⟩

theorem neg_sit_of {F : Fm → Fm} (h : ∃ (D : Type) (_ : Nonempty D) (M : Str D),
    RelModels M ∧ M.Valid (Blocks.Con F) ∧ M.Valid (F (Blocks.Con F))) :
    ¬ Proves S (Blocks.sit F) := by
  obtain ⟨_,⟨x⟩,M,t,c,p⟩ := h
  intro e
  exact Blocks.sound t e (fun _ => x) (c (fun _ => x)) (p (fun _ => x))


theorem whole_lower :
    ¬ Proves S (Flat.goal .pind) :=
  neg_sit_of (F := Flat.box .pind) whole_counter

end
end Rank.Face


