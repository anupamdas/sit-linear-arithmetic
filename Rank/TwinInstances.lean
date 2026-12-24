import Rank.TwinLogic
/-! # The whole-word D3 criterion and a common countermodel -/
namespace Rank.Joint

open SIT SIT.Semantics SIT.Form Blocks Blocks.Parser
open Rank.Gap Rank.Gap.Check
open Rank.Segmented (D)
noncomputable section

open SIT.Words

theorem proper_box (t : Graph.Test) (a : Fm) : B t a ≠ a := by
  have v := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (code_bounds a).1
  have e : a.len < (B t a).len := by
    change a.len < (all 2 (imp (Numeral.num 2 (code a)) (ex 3 t.check))).len
    rw [Form.len,Form.len,Numeral.num_len,if_neg (by decide : 2 ≠ (0:ℕ))]
    omega
  exact fun q => e.ne (congrArg Form.len q.symm)

theorem flat_d3_iff (a : Fm) : Proves S (d3 F a) ↔ Proves S a := by
  apply (flat_imp_flat a (F a)).trans
  rw [or_iff_right (proper_box (Flat.printed .pind) a)]
  refine ⟨?_,Whole.d1⟩
  intro p
  exact (Whole.correct a _).mp (sound standard_models p (fun _ => 0))

theorem flat_gen_iff (i : ℕ) (a : Fm) :
    Proves S (imp (F a) (F (all i a))) ↔ Proves S a := by
  have h : all i a ≠ a := by
    intro e
    have v := congrArg Form.len e
    rw [Form.len] at v
    omega
  rw [flat_imp_flat,or_iff_right h]
  refine ⟨?_,standard_closed.gen _ _⟩
  intro p
  exact standard_closed.mp _ _ ⟨[],.snoc .nil (.ax (.inl (.t _ _)))⟩ p

theorem true_trace :
    ∃ (Z : Type) (_ : Nonempty Z) (M : Str Z), RelModels M ∧ IsTrace M F truth ∧ IsTrace M D truth :=
  realize ⟨truth_closed.thm,fun _ => id,truth_closed⟩

def Fails (M : Str Z) (f : Fm → Fm) :=
  M.Valid (Con f) ∧ M.Valid (f (Con f)) ∧ M.Valid (neg (f (f (Con f))))

theorem also_false {f : Fm → Fm} (c : Correct f) (n : ¬Proves S (Con f))
    {Z : Type} {M : Str Z} (h : IsTrace M f truth) : Fails M f := by
  have b : ¬truth bot := fun a => a (fun _ => 0) (fun _ => rfl)
  exact ⟨fun σ v => b ((h _ σ).mp v),fun σ => (h _ σ).mpr c.con,
    fun σ v => n ((c _ _).mp ((h _ σ).mp v (fun _ => 0)))⟩

theorem flat_no_con : ¬Proves S (Con F) := by
  obtain ⟨_,⟨x⟩,M,d,t⟩ := (flat_traces (fun _ => True)).mpr (by simp)
  exact fun p => sound d p (fun _ => x) ((t _ _).mpr trivial)

theorem common_countermodel :
    ∃ (Z : Type) (_ : Nonempty Z) (M : Str Z), RelModels M ∧ Fails M F ∧ Fails M D := by
  obtain ⟨Z,h,M,d,x,y⟩ := true_trace
  exact ⟨Z,h,M,d,also_false Whole.correct flat_no_con x,
    also_false Print.correct Segmented.S_con_independent.1 y⟩

theorem flat_d3_independent : Segmented.Independent (d3 F (Con F)) := by
  have t := Segmented.S_true_of_T (a := d3 F (Con F)) ⟨B_wf _ _,B_wf _ _⟩
    (Whole.T_on_S_d3 0 _)
  exact ⟨mt (flat_d3_iff _).mp flat_no_con,fun p => sound standard_models p (fun _ => 0) (t _)⟩

end
end Rank.Joint

