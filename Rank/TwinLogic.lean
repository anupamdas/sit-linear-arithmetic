import Rank.TwinTrace
import Rank.IncludeFlatStrict
/-! # Boolean comparison and consequences for individual instances -/
namespace Rank.Joint

open SIT SIT.Semantics SIT.Form Blocks Blocks.Parser
open Rank.Gap Rank.Gap.Check
open Rank.Segmented (D)
noncomputable section


inductive Test where
  | flat : Fm → Test
  | segmented : Fm → Test
  | deny : Test → Test
  | arrow : Test → Test → Test

def Test.holds (X Y : Fm → Prop) : Test → Prop
  | .flat a => X a
  | .segmented a => Y a
  | .deny t => ¬t.holds X Y
  | .arrow t u => t.holds X Y → u.holds X Y

def Test.sentence : Test → Fm
  | .flat a => F a
  | .segmented a => D a
  | .deny t => neg t.sentence
  | .arrow t u => imp t.sentence u.sentence

theorem Test.wf (t : Test) : t.sentence.WF := by
  induction t with
  | flat | segmented => exact B_wf _ _
  | deny _ ih => exact ih
  | arrow _ _ u v => exact ⟨u,v⟩

theorem Test.read {Z : Type} (M : Str Z) (σ : Val Z) (t : Test) :
    M.sat σ t.sentence ↔ t.holds (fun a => M.sat σ (F a)) (fun a => M.sat σ (D a)) := by
  induction t with
  | flat | segmented => rfl
  | deny _ ih => exact not_congr ih
  | arrow _ _ u v => exact imp_congr u v

theorem boolean_iff (t : Test) :
    Proves S t.sentence ↔ ∀ X Y, Admissible X Y → t.holds X Y := by
  constructor
  · intro p X Y h
    obtain ⟨Z,⟨z⟩,M,f,r,q⟩ := realize h
    let σ : Val Z := fun _ => z
    have e : (fun a => M.sat σ (F a)) = X := funext fun a => propext (r a σ)
    have g : (fun a => M.sat σ (D a)) = Y := funext fun a => propext (q a σ)
    rw [← e,← g]
    exact (t.read M σ).mp (sound f p σ)
  intro k
  exact Blocks.complete t.wf (fun M h σ => (t.read M σ).mpr (k _ _ (necessary h σ)))

theorem flat_imp_flat (a b : Fm) :
    Proves S (imp (F a) (F b)) ↔ b = a ∨ Proves S b := by
  apply (boolean_iff (.arrow (.flat a) (.flat b))).trans
  constructor
  · intro h
    exact h (fun c => c=a ∨ Proves S c) (fun _ => True)
      ⟨fun _ => Or.inr, by simp, all_closed⟩ (.inl rfl)
  rintro (rfl|p) X Y d
  · exact id
  exact fun _ => d.thm _ p

theorem segmented_imp_flat (a b : Fm) :
    Proves S (imp (D a) (F b)) ↔ Proves S b := by
  apply (boolean_iff (.arrow (.segmented a) (.flat b))).trans
  exact ⟨fun h => h (Proves S) (fun _ => True) ⟨fun _ => id,by simp,all_closed⟩ trivial,
    fun p _ _ d _ => d.thm _ p⟩

theorem flat_imp_segmented (a b : Fm) :
    Proves S (imp (F a) (D b)) ↔ Segmented.available [a] b := by
  apply (boolean_iff (.arrow (.flat a) (.segmented b))).trans
  rw [← Segmented.imp_iff]
  apply Iff.trans _ (Segmented.boolean_iff (.arrow (.claim a) (.claim b))).symm
  exact ⟨fun h Y d => h Y Y ⟨d.thm,fun _ => id,d⟩,
    fun h _ Y d e => h Y d.closed (d.incl _ e)⟩

end
end Rank.Joint

