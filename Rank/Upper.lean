import Rank.ReadPositive

/-!
# Uniform upper bounds at every level, including zero
-/

namespace Rank.Positive

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Rank.Print
open scoped SIT.Sharp
open SIT.FragLengthGraph (lengthF)
noncomputable section
variable {M : FragTable.Model} {w x y z a b t : X M} {i k : ℕ} {e : Bool} {Γ : Ctx M.D}


open FragModal FragModal.Replay FragNode FragNode.Pass FragNode.Names FragPositive.Binary
open FragCheck.GuardBridge (base schema)
open FragPositive (T equivalent length_meaning)
open FragPositive.Replay (first_pass)
open SIT.Form (imp)
open Blocks (Proves)

theorem compare_boxes (hi : 1 ≤ i) (A : Fm) :
    (T i).Proves (imp (FragPositive.box i A) (box (.ind i) A)) := by
  refine (equivalent hi (A := imp (FragPositive.box i A) (box (.ind i) A)) ⟨((Fixed.withChecker (FragPositive.checker i)).wellFormed.box A).1,
    Blocks.B_wf _ _⟩).mpr ?_
  intro D R h σ
  have l := length_meaning h hi
  exact fun v => ((read hi h l).boxed σ A).mpr ((FragPositive.reads hi h l).boxed σ A |>.mp v)

/-- The replay construction is the original one up to the last fixed
implication. Its conclusion uses exactly the formula of this checker. -/
theorem polynomial (hi : 1 ≤ i) (A : Fm) :
    ∃ d, (T i).Proves (UniformB.replaySentence (printed (.ind i)) A d) := by
  obtain ⟨xs,x⟩ := FragPositive.Replay.nodes (FragPositive.quantified hi) A
  obtain ⟨ys,y⟩ := FragPositive.Replay.axioms (FragPositive.Replay.frames hi)
  obtain ⟨zs,z⟩ := FragPositive.Binary.library hi
  obtain ⟨us,u⟩ := Names.table_blocks hi
  let W := (xs ++ ys ++ zs ++ us).filter (· != 0)
  have hw : 0 ∉ W := by simp [W]
  obtain ⟨C,nodes⟩ := x W hw (fun j h ne => by simp [W,h,ne])
  obtain ⟨B,ax⟩ := y W hw (fun j h ne => by simp [W,h,ne])
  have lib := z W hw (fun j h ne => by simp [W,h,ne])
  obtain ⟨_,_,_,_,_,names,_⟩ := u W hw (fun j h ne => by simp [W,h,ne])
  obtain ⟨k,build⟩ := first_pass hw nodes
  obtain ⟨J,steps⟩ := FragPositive.Binary.ready hi lib names B k (radius A) A
    (by unfold radius Marking.depth; omega)
  have tail := (basis (T i)).chain
    (last_imp FragU.cleanLength hi hw (FragPositive.checker i) A) (compare_boxes hi A)
  obtain ⟨d,run⟩ := fixed_poly (hp hi) A tail k J
  refine ⟨d,(equivalent hi (UniformB.replaySentence_wf _ A d)).mpr ?_⟩
  intro D R H σ
  apply (sat_replay (printed (.ind i)) H.ring A d σ).mpr
  intro n pr
  have reader := read hi H (length_meaning H hi)
  obtain ⟨p,rfl,src⟩ := (reader.cert n A).mp pr
  obtain ⟨t,s,full,inv,le⟩ := build H src
  have ready := steps H src full inv le (ax H (A := A) full inv)
  have cl := FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi)
  obtain ⟨q,bq,hq⟩ := run H hi (base H FragU.cleanLength (length_meaning H hi))
    (schema H FragU.cleanLength (length_meaning H hi)) (cl.toCorrect.labels (hp hi)) src ready
  exact ⟨q.code,bq,(reader.cert q.code _).mpr ⟨q,rfl,hq⟩⟩

theorem positive_d3 (hi : 1 ≤ i) (A : Fm) :
    (T i).Proves (imp (box (.ind i) A) (box (.ind i) (box (.ind i) A))) := by
  obtain ⟨_,p⟩ := polynomial hi A
  refine (equivalent hi (A := imp (box (.ind i) A) (box (.ind i) (box (.ind i) A))) ⟨Blocks.B_wf _ _,Blocks.B_wf _ _⟩).mpr ?_
  intro D R H
  have L := length_meaning H hi
  exact (read hi H L).d3 (FragCalc.sound (base H FragU.cleanLength L)
    (schema H FragU.cleanLength L) p)

theorem positive_sit (hi : 1 ≤ i) : (T i).Proves (goal (.ind i)) :=
  sit_of_laws _ (printed (.ind i)) (fun p => FragPresentation.Modal.d1 (read hi) p)
    (FragPresentation.Modal.d2 (read hi)) (positive_d3 hi _)

theorem T_replay (i : ℕ) (A : Fm) :
    ∃ d, Proves (Blocks.T i) (UniformB.replaySentence (printed (.ind i)) A d) := by
  cases i
  · exact zero_replay A
  · exact polynomial (by omega) A

theorem T_d3 (i : ℕ) (A : Fm) :
    Proves (Blocks.T i) (imp (box (.ind i) A) (box (.ind i) (box (.ind i) A))) := by
  cases i
  · exact zero_d3 A
  · exact positive_d3 (by omega) A

theorem T_sit (i : ℕ) : Proves (Blocks.T i) (goal (.ind i)) := by
  cases i
  · exact zero_sit
  · exact positive_sit (by omega)


end
end Rank.Positive

