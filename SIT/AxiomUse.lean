import SIT.AxiomGuard
import SIT.AxiomReady

/-!
# Applying a finite axiom template to an arbitrary model row

The variable list comes solely from the three fixed proofs. After it has
been chosen the uniform exponent is computed, independently of the data
in the model or of the mark depth.
-/
namespace SIT.AxiomFrame.Scheme
open Form Scan Words Stable OrdinaryH WordReplay
open Scan.Grammar (counts)
open Param (Model)
open NodeLayout (Data)
open Semantics.RingOps (Word)

private theorem self_sub (r : Term) : r ∈ r.subs := by
  cases r <;> simp [Term.subs]

theorem use_rate {s : Scheme} (hg : s.good) :
    ∃ xs : List Nat, ∀ W : List Nat, (∀ i ∈ xs, i ≠ 0 → i ∈ W) → 0 ∉ W → ∃ E, s.Use W E := by
  obtain ⟨xs,xs'⟩ := Stable.emit_template (provable hg) 0
  obtain ⟨ys,ys'⟩ := VarCert.complete
  obtain ⟨zs,zs'⟩ := NameTemplates.library
  refine ⟨xs ++ ys ++ zs,?_⟩
  intro W hw h0
  rw [List.forall_mem_append,List.forall_mem_append] at hw
  obtain ⟨V,vc⟩ := ys' W h0 hw.1.2
  obtain ⟨L,sp⟩ := NameTemplates.separation h0 (zs' W h0 hw.2)
  obtain ⟨C,prep⟩ := Term.prepare W
  obtain ⟨D,rd⟩ := Term.ready vc h0 s.root hg.1 C
  obtain ⟨E,run⟩ := xs' W hw.1.1 C (D+V+L)
  refine ⟨E,?_⟩
  intro m k A p t q ρ hk hc sep h cert ha hq
  have le : s.root.level ≤ k+1 := Nat.le_trans hg.2.2.1 (Nat.succ_le_succ hk)
  obtain ⟨f,hf,hs,look⟩ := prep h hg.1 hg.2.1 le hc ha
  have access : ∀ i ∈ s.root.subs, Known h ρ f i ∧
      m.M.le (i.eval ρ).scale (ModelMark.weight m (s.root.eval ρ)) := by
    intro i hi
    obtain ⟨hit,ht,hf,hn,hj⟩ := look i hi
    exact ⟨⟨hit,hf,hn,hj⟩,m.R.trans ht
      (Word.left_le_cat_scale m.ind _ (m.R.stream m.ind).sep)⟩
  rw [← printed hg (access _ (self_sub _)).1]
  apply run hq hf hs
  intro B hb
  obtain ⟨b,hb₀,rfl⟩ := List.mem_map.mp hb
  rcases List.mem_append.mp hb₀ with ha₀|ha₀
  · exact fun v e hv => (rd h cert hf hs hc access b ha₀ v e hv).raise (by omega)
  · exact guards hg vc sp sep access (by omega) (by omega) b ha₀

end SIT.AxiomFrame.Scheme
