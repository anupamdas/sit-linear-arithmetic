import Rank.Segmented
import Rank.Closure
import Rank.LedgerAccept
import Rank.SourceLaws
import Rank.ShelfPrepare
import Rank.Stock

/-! # Internal second incompleteness for the segmented directory

Both sides of the separation concern the fixed sentence about S. In
particular, changing the metatheory does not change either box.
-/
namespace Rank.Segmented

open SIT SIT.Semantics SIT.Form Blocks Blocks.Parser
open Rank.Gap.Check

noncomputable section

abbrev D := box .pind
abbrev C := consistency .pind


theorem obstruction : ObstructionReady := by
  intro Δ d ps fs y n
  obtain ⟨m,wide,s,g,t,h⟩ := stock _ (specCertified ps fs) (standard_spec d ps fs y n)
  exact ⟨m,wide,s,g,t,no_short_from g (prepare g h) accepts_spec⟩

theorem supply : ∀ Δ, Closed Δ → Face.OrdinarySupply Δ := obstruction.supply

theorem traces (Γ : Fm → Prop) :
    (∃ (X : Type) (_ : Nonempty X) (M : Str X), RelModels M ∧ IsTrace M D Γ) ↔
      Closed Γ := Engine.all_traces supply Γ

theorem countermodel :
    ∃ (X : Type) (_ : Nonempty X) (M : Str X), RelModels M ∧
      M.Valid C ∧ M.Valid (D C) ∧ M.Valid (neg (D (D C))) := Face.s_counter supply

theorem negative :
    ¬Proves S (goal .pind) ∧ ¬Proves S (d3 D C) := Face.s_negative supply

theorem fixed_separation (i : ℕ) :
    Proves (T i) (goal .pind) ∧ ¬Proves S (goal .pind) :=
  ⟨Print.T_on_S i,negative.1⟩

theorem d3_separation (i : ℕ) :
    Proves (T i) (d3 D C) ∧ ¬Proves S (d3 D C) :=
  ⟨Print.T_on_S_d3 i C,negative.2⟩

theorem S_true_of_T {a : Fm} (w : a.WF) (h : Proves (T 0) a) : truth a :=
  (T_iff _ w).mp h FragBuss.standard (FragBuss.standard_models 0)

def Independent (a : Fm) := ¬Proves S a ∧ ¬Proves S (neg a)
private theorem indep {a : Fm} (n : ¬Proves S a) (h : truth a) : Independent a :=
  ⟨n,fun p => sound standard_models p (fun _ => 0) (h _)⟩

theorem S_sit_independent : Independent (goal .pind) :=
  indep negative.1 (S_true_of_T ⟨B_wf _ _,B_wf _ _⟩ (Print.T_on_S 0))

theorem S_d3_independent : Independent (d3 D C) :=
  indep negative.2 (S_true_of_T ⟨B_wf _ _,B_wf _ _⟩ (Print.T_on_S_d3 0 C))

theorem S_con_independent : Independent C :=
  indep (not_provable_con (supply _ all_closed).finite) Print.correct.con

end
end Rank.Segmented

