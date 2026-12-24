import Rank.TwinInstances

/-! # The two internal SIT sentences are incomparable over S -/
namespace Rank.Joint

open SIT SIT.Semantics SIT.Form Blocks Blocks.Parser
open Rank.Gap Rank.Gap.Check
open Rank.Segmented (D)
noncomputable section



def Safe {Z : Type} (M : Str Z) := M.Valid (Con F) ∧ M.Valid (Con D)

theorem flat_only :
    ∃ (Z : Type) (_ : Nonempty Z) (M : Str Z), RelModels M ∧ Safe M ∧
      M.Valid (sit F) ∧ M.Valid (neg (sit D)) := by
  obtain ⟨Z,h,M,u,x,y⟩ := realize (X := Proves S) (Y := truth)
    ⟨fun _ => id,truth_closed.thm,truth_closed⟩
  have t := also_false Print.correct Segmented.S_con_independent.1 y
  have c : M.Valid (Con F) := fun σ q => Blocks.consistent ((x _ σ).mp q)
  exact ⟨Z,h,M,u,⟨c,t.1⟩,fun σ _ q => flat_no_con ((x _ σ).mp q),
    fun σ q => q (t.1 σ) (t.2.1 σ)⟩

/-- Here even the traces on every standard formula can be identical. -/
theorem segmented_only :
    ∃ (Z : Type) (_ : Nonempty Z) (M : Str Z), RelModels M ∧ Safe M ∧
      M.Valid (sit D) ∧ M.Valid (neg (sit F)) ∧ ∀ a, M.Valid (iff (F a) (D a)) := by
  obtain ⟨A,⟨v⟩,N,b,k,j⟩ := Face.distinguish
  have h : Closed N.Valid :=
    ⟨fun _ p => sound b p,fun _ _ g e σ => g σ (e σ),fun i _ g σ z => g (set σ i z)⟩
  obtain ⟨Z,r,M,u,x,y⟩ := realize (X := N.Valid) (Y := N.Valid) ⟨h.thm,fun _ => id,h⟩
  have w : ¬N.Valid bot := fun g => g (fun _ => v) (fun _ => rfl)
  have f : M.Valid (Con F) := fun σ t => w ((x _ σ).mp t)
  have d : M.Valid (Con D) := fun σ t => w ((y _ σ).mp t)
  have z : ¬N.Valid (Con D) := fun g => g (fun _ => v) (j _)
  exact ⟨Z,r,M,u,⟨f,d⟩,fun σ _ q => z ((y _ σ).mp q),
    fun σ q => q (f σ) ((x _ σ).mpr k),fun a σ => (x a σ).trans (y a σ).symm⟩

theorem incomparable :
    (¬Proves S (imp (sit F) (sit D))) ∧ (¬Proves S (imp (sit D) (sit F))) := by
  obtain ⟨_,⟨x⟩,M,d,_,g,q⟩ := flat_only
  obtain ⟨_,⟨y⟩,N,f,_,h,r,_⟩ := segmented_only
  exact ⟨fun p => q (fun _ => x) (sound d p _ (g _)),
    fun p => r (fun _ => y) (sound f p _ (h _))⟩

theorem incomparable_safe :
    (¬Proves S (imp (Con D) (imp (sit F) (sit D)))) ∧
    (¬Proves S (imp (Con D) (imp (sit D) (sit F)))) := by
  obtain ⟨_,⟨x⟩,M,d,t,g,q⟩ := flat_only
  obtain ⟨_,⟨y⟩,N,f,v,h,r,_⟩ := segmented_only
  exact ⟨fun p => q (fun _ => x) (sound d p _ (t.2 _) (g _)),
    fun p => r (fun _ => y) (sound f p _ (v.2 _) (h _))⟩

end
end Rank.Joint

