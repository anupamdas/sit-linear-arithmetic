import SIT.AxiomCases
import SIT.NodeFinish
import SIT.NodeBasic

/-! Taking a single finite maximum over the axiom schemes in ordinary H. -/
namespace SIT.AxiomFrame
open NodeLayout OrdinaryH Scan Words
open Param (Model)
open Arithmetic (base)
open SIT.WordReplay

def Scheme.Use (s : Scheme) (W : List Nat) (E : Nat) :=
  ∀ {m : Model} {k : Nat} {A : Fm} {p t q : m.R.Word} {ρ : Env m},
    8 ≤ k → s.root.checks ρ → s.sep ρ → Data W k A p t → NodeCert.Certified t q →
    (m.R.stream m.ind).member p (s.root.eval ρ) → Good (labels m) q →
    Emits (labels m) E q (s.root.eval ρ) (tableLift checker t (s.root.eval ρ))

private theorem collect (one : ∀ s : Scheme, s.good → Ready (fun W => ∃ E, s.Use W E))
    (ss : List Scheme) (allGood : ∀ s ∈ ss, s.good) :
    Ready (fun W => ∃ E, ∀ s ∈ ss, s.Use W E) := by
  induction ss with
  | nil => exact ⟨[],fun _ _ _ => ⟨0,by simp⟩⟩
  | cons s ss ih =>
    rw [List.forall_mem_cons] at allGood
    obtain ⟨xs,h⟩ := (one s allGood.1).and (ih allGood.2)
    refine ⟨xs,?_⟩
    intro W hw hc
    obtain ⟨⟨i,g⟩,⟨j,f⟩⟩ := h W hw hc
    refine ⟨max i j,?_⟩
    intro r hr m k A p t q ρ hk hρ sep data cert ha hu
    rcases List.mem_cons.mp hr with rfl|hr
    · exact (g hk hρ sep data cert ha hu).raise (Nat.le_max_left _ _)
    · exact (f r hr hk hρ sep data cert ha hu).raise (Nat.le_max_right _ _)

theorem family_of {k : Nat} (hk : 8 ≤ k) (hb : baseDepth ≤ k)
    (one : ∀ s : Scheme, s.good → Ready (fun W => ∃ E, s.Use W E)) :
    AxiomFamily k := by
  obtain ⟨ss,good,cover⟩ := schemes
  obtain ⟨xs,h⟩ := collect one ss good
  refine ⟨xs,?_⟩
  intro W hw hc
  obtain ⟨i,g⟩ := basic_rate hw
  obtain ⟨j,f⟩ := h W hw hc
  refine ⟨max i j,?_⟩
  intro m A p t q a u data cert ha ax e hu
  rcases cover ax with basic|⟨s,hs,ρ,hρ,sep,rfl⟩
  · exact (basic_emit g data hb ha basic hu).raise (Nat.le_max_left _ _)
  · exact (f s hs hk hρ sep data (cert.extend e) ha hu).raise (Nat.le_max_right _ _)

end SIT.AxiomFrame
