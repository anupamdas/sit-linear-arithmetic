import Blocks.Blocks

/-!
# The ordinary structural checker for the PIND presentation

The logic and finite base test are shared with the existing checker.
The half-step branch is a literal comparison including all four
occurrences of the matrix. The grouped version has the identical
extension on decoded proof lists.
-/

namespace Blocks
open SIT SIT.Form SIT.Replay SIT.Checker SIT.Words SIT.Decode

def checkPind (a : Fm) : Bool :=
  match FragCheck.candidate a with
  | none => false
  | some f => sharp f && FragCheck.wf f && decide (1 ∉ f.vars) && decide (a = pind f)

def checkAx (a : Fm) := FragCheck.checkAx noInd base a || checkPind a

def checkStep (l : List Fm) (a : Fm) := checkAx a || checkMP l a || checkGen l a

def checkList (l : List Fm) : List Fm → Bool
  | [] => true
  | a :: r => checkStep l a && checkList (l ++ [a]) r

def checkGroups (l : List Fm) : List Chunk → Bool
  | [] => true
  | s :: ss => checkList l s.lines && checkGroups (l ++ [s.claim]) ss

def flat (p : List Fm) (a : Fm) :=
  checkList [] p && decide (p.getLast? = some a)

def raw (p a : Nat) :=
  match decodeProof p,decodeFormula a with
  | some l,some f => flat l f
  | _,_ => false

variable {l p : List Fm} {a : Fm} {s : Chunk} {ss : List Chunk} {x y : Nat}

theorem candidate_pind (f : Fm) : FragCheck.candidate (pind f) = some f := rfl

theorem checkPind_iff : checkPind a = true ↔ PindAx a := by
  constructor
  · unfold checkPind
    split
    · intro h; contradiction
    · simp only [Bool.and_eq_true,FragCheck.wf_iff,decide_eq_true_eq]
      exact fun h => ⟨_,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
  · rintro ⟨f,hf,hw,h1,rfl⟩
    simp [checkPind,candidate_pind,hf,FragCheck.wf_iff,hw,h1]

theorem checkAx_iff : checkAx a = true ↔ S.ax a := by
  rw [checkAx,Bool.or_eq_true,FragCheck.checkAx_iff,checkPind_iff]
  rfl

theorem checkStep_iff : checkStep l a = true ↔ Step S l a := by
  simp only [checkStep,Bool.or_eq_true,checkAx_iff,checkMP_iff]
  constructor
  · rintro ((h|⟨_,ha,hi⟩)|h)
    · exact .ax h
    · exact .mp ha hi
    unfold checkGen at h
    split at h
    · exact .gen _ (of_decide_eq_true h)
    · contradiction
  · intro h
    cases h with
    | ax ha => exact .inl (.inl ha)
    | mp ha hi => exact .inl (.inr ⟨_,ha,hi⟩)
    | gen _ ha => exact .inr (decide_eq_true ha)

theorem checkList_snoc (p : List Fm) :
    checkList l (p ++ [a]) = (checkList l p && checkStep (l ++ p) a) := by
  induction p generalizing l with
  | nil => simp [checkList]
  | cons _ _ ih => simp [checkList,ih,Bool.and_assoc]

theorem checkList_iff : checkList l p = true ↔ Derivation S l p := by
  constructor
  · induction p generalizing l with
    | nil => exact fun _ => .nil
    | cons _ _ ih =>
      rw [checkList,Bool.and_eq_true,checkStep_iff]
      exact fun h => (Derivation.single h.1).append (ih h.2)
  · intro h
    induction h with
    | nil => rfl
    | snoc _ h ih =>
      rw [checkList_snoc,Bool.and_eq_true,checkStep_iff]
      exact ⟨ih,h⟩

theorem checkGroups_snoc (ss : List Chunk) :
    checkGroups l (ss ++ [s]) =
    (checkGroups l ss && checkList (l ++ exports ss) s.lines) := by
  induction ss generalizing l with
  | nil => simp [checkGroups,exports]
  | cons _ _ ih => simp [checkGroups,ih,exports,Bool.and_assoc]

theorem checkGroups_iff : checkGroups [] ss = true ↔ Good S ss := by
  constructor
  · suffices ∀ z : List Chunk, Good S z → checkGroups (exports z) ss = true →
        Good S (z ++ ss) by simpa [exports] using this [] .nil
    induction ss with
    | nil => exact fun z hz _ => by simpa using hz
    | cons t ts ih =>
      intro z hz
      rw [checkGroups,Bool.and_eq_true,checkList_iff]
      rintro ⟨h,hr⟩
      simpa using ih (z ++ [t]) (hz.snoc h) (by simpa using hr)
  · intro h
    induction h with
    | nil => rfl
    | snoc _ hd ih =>
      rw [checkGroups_snoc,List.nil_append,Bool.and_eq_true,checkList_iff]
      exact ⟨ih,hd⟩

theorem flat_iff : flat p a = true ↔ Checks S p a := by
  rw [flat,Bool.and_eq_true,checkList_iff,decide_eq_true_eq,
    List.getLast?_eq_some_iff,checks_iff]
  exact ⟨fun ⟨h,q,e⟩ => ⟨q,e,h⟩,fun ⟨q,e,h⟩ => ⟨h,q,e⟩⟩

theorem raw_iff : raw x y = true ↔
    ∃ l f, proofCode l = x ∧ code f = y ∧ Checks S l f := by
  constructor
  · unfold raw
    split
    · rename_i hx hy
      exact fun h => ⟨_,_,decodeProof_iff.mp hx,decodeFormula_iff.mp hy,flat_iff.mp h⟩
    · intro h; contradiction
  · rintro ⟨l,f,rfl,rfl,h⟩
    rwa [raw,decodeProof_code,decodeFormula_code,flat_iff]

theorem standard_S : (∃ x, raw x (code a) = true) ↔ Proves S a := by
  rw [← checks_exists]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨l,f,_,he,hf⟩ := raw_iff.mp h
    cases code_inj he
    exact ⟨l,hf⟩
  · rintro ⟨l,h⟩
    exact ⟨_,raw_iff.mpr ⟨_,_,rfl,rfl,h⟩⟩

theorem standard_T (i : Nat) :
    FragCheck.checkProof (FragPresentation.admits FragLengthGraph.lengthF i) base p a =
      true ↔ Checks (T i) p a :=
  FragCheck.checkProof_iff.trans checks_iff.symm

end Blocks

