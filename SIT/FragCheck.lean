import SIT.FragCalc
import SIT.CodeCheck

/-!
# The ordinary proof test for a chosen induction scheme

The syntax, numerical decoding, proof-line separators, modus ponens and
generalization tests are those of the original Hilbert checker. To share
the logical test we use one disjointness fact. Among axioms over an empty
finite base only induction can have the shape
`imp (neg (imp _ _)) (all 0 M)`. The logical branch therefore invokes the
original checker only outside this shape. Base membership remains independent.
The induction branch reassembles the whole instance and compares literal
formulas, so repeated matrices are checked for equality.
-/

namespace SIT.FragCheck
open Form Replay Decode Words

/-- Test binder side conditions throughout a prospective matrix. -/
def wf : Fm → Bool
  | .atom _ => true
  | .hole i _ => nomatch i
  | .neg a | .all _ a => wf a
  | .imp a b | .iff a b => wf a && wf b
  | .bd x y a => (x != y) && wf a

theorem wf_iff (a : Fm) : wf a = true ↔ a.WF := by
  induction a with
  | hole i => cases i
  | _ => simp_all [wf, WF]

/-- A necessary shape for induction that excludes every logical scheme. -/
def candidate : Fm → Option Fm
  | .imp (.neg (.imp _ _)) (.all 0 A) => some A
  | _ => none

@[simp] theorem candidate_ind (A : Fm) : candidate A.inductionAx = some A := rfl

def logical (a : Fm) : Bool := (candidate a).isNone && Checker.checkAx [] a

def checkInd (I : Fm → Bool) (a : Fm) : Bool :=
  match candidate a with
  | some A => I A && wf A && decide (1 ∉ A.vars) && decide (A.inductionAx = a)
  | none => false

def checkAx (I : Fm → Bool) (b : List Fm) (a : Fm) : Bool :=
  logical a || decide (a ∈ b) || checkInd I a

variable {I : Fm → Bool} {b Γ p : List Fm} {a : Fm}

theorem checkInd_iff : checkInd I a = true ↔
    ∃ A : Fm, I A = true ∧ A.WF ∧ 1 ∉ A.vars ∧ A.inductionAx = a := by
  constructor
  · intro h
    unfold checkInd at h
    split at h
    · simp only [Bool.and_eq_true, wf_iff, decide_eq_true_eq] at h
      exact ⟨_,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
    · contradiction
  · rintro ⟨A,ha,hw,hf,rfl⟩
    simp [checkInd,ha,wf_iff,hw,hf]

theorem logical_sound (h : logical a = true) : FragCalc.Ax I b Empty a := by
  simp only [logical, Bool.and_eq_true, Checker.checkAx_iff] at h
  obtain ⟨hc,ha⟩ := h
  cases ha with
  | k A B => exact .k A B
  | s A B C => exact .s A B C
  | cl A B => exact .cl A B
  | iL A B => exact .iL A B
  | iR A B => exact .iR A B
  | iI A B => exact .iI A B
  | dist x A B => exact .dist x A B
  | t x A => exact .t x A
  | four x A => exact .four x A
  | comm x y A => exact .comm x y A
  | five x A => exact .five x A
  | eqRefl x => exact .eqRefl x
  | eqSymm x y => exact .eqSymm x y
  | eqTrans x y z => exact .eqTrans x y z
  | den x y h => exact .den x y h
  | ax12 x y A => exact .ax12 x y A
  | congr c x y => exact .congr c x y
  | atomVac a x h => exact .atomVac a x h
  | bd x y A h => exact .bd x y A h

  | holeCong i => cases i
  | holeVac i => cases i
  | basic _ he => simp at he
  | ind => simp at hc

/-- Decompose a recognised fragment axiom into precisely the three
    families needed for structural checking and marking. -/
theorem cases_ax (h : FragCalc.Ax I b Empty a) :
    logical a = true ∨ a ∈ b ∨
      ∃ A : Fm, I A = true ∧ A.WF ∧ 1 ∉ A.vars ∧ A.inductionAx = a := by
  cases h with
  | k A B =>
    have hc : candidate (A.imp (B.imp A)) = none := by unfold candidate; split <;> simp_all
    exact .inl (Bool.and_eq_true_iff.mpr ⟨by rw [hc]; rfl, Checker.checkAx_complete (.k A B)⟩)
  | s A B C => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.s A B C)⟩)
  | cl A B => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.cl A B)⟩)
  | iL A B => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.iL A B)⟩)
  | iR A B => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.iR A B)⟩)
  | iI A B => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.iI A B)⟩)
  | dist x A B => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.dist x A B)⟩)
  | t x A => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.t x A)⟩)
  | four x A => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.four x A)⟩)
  | comm x y A => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.comm x y A)⟩)
  | five x A => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.five x A)⟩)
  | eqRefl x => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.eqRefl x)⟩)
  | eqSymm x y => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.eqSymm x y)⟩)
  | eqTrans x y z => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.eqTrans x y z)⟩)
  | den x y h => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.den x y h)⟩)
  | ax12 x y A => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.ax12 x y A)⟩)
  | congr c x y => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.congr c x y)⟩)
  | atomVac a x h => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.atomVac a x h)⟩)
  | bd x y A h => exact .inl (Bool.and_eq_true_iff.mpr ⟨rfl,Checker.checkAx_complete (.bd x y A h)⟩)

  | holeCong i => cases i
  | holeVac i => cases i
  | basic _ he => rw [embed_empty]; exact .inr (.inl he)
  | ind A ha hw hf => rw [embed_empty]; exact .inr (.inr ⟨A,ha,hw,hf,rfl⟩)

theorem checkAx_iff : checkAx I b a = true ↔ FragCalc.Ax I b Empty a := by
  simp only [checkAx, Bool.or_eq_true, decide_eq_true_eq, checkInd_iff, or_assoc]
  refine ⟨?_, cases_ax⟩
  rintro (h | h | ⟨A,ha,hw,hf,rfl⟩)
  · exact logical_sound h
  · simpa only [embed_empty] using (FragCalc.Ax.basic (admitInd := I) (P := Empty) a h)
  · simpa only [embed_empty] using
      (FragCalc.Ax.ind (admitInd := I) (b := b) (P := Empty) A ha hw hf)

theorem checkAx_sound (h : checkAx I b a = true) : FragCalc.Ax I b Empty a :=
  checkAx_iff.mp h

theorem checkAx_complete (h : FragCalc.Ax I b Empty a) : checkAx I b a = true :=
  checkAx_iff.mpr h

/-! ## Inference rules, list proofs and ordinary proof codes -/

open Checker (checkMP checkGen checkMP_iff)

def checkStep (I : Fm → Bool) (b Γ : List Fm) (a : Fm) : Bool :=
  checkAx I b a || checkMP Γ a || checkGen Γ a

theorem checkStep_iff : checkStep I b Γ a = true ↔ Step (FragCalc.H I b Empty) Γ a := by
  simp only [checkStep, Bool.or_eq_true, checkAx_iff, checkMP_iff]
  constructor
  · rintro ((h | ⟨A, ha, hi⟩) | hg)
    · exact .ax h
    · exact .mp ha hi
    · unfold checkGen at hg
      split at hg
      · exact .gen _ (of_decide_eq_true hg)
      · contradiction
  · intro h
    cases h with
    | ax ha => exact .inl (.inl ha)
    | mp ha hi => exact .inl (.inr ⟨_, ha, hi⟩)
    | gen x ha => exact .inr (decide_eq_true ha)

/-- The context is precisely the previously accepted prefix of the proof. -/
def checkDerivation (I : Fm → Bool) (b Γ : List Fm) : List Fm → Bool
  | [] => true
  | a :: p => checkStep I b Γ a && checkDerivation I b (Γ ++ [a]) p

theorem checkDerivation_snoc (I : Fm → Bool) (b Γ p : List Fm) (a : Fm) :
    checkDerivation I b Γ (p ++ [a]) =
      (checkDerivation I b Γ p && checkStep I b (Γ ++ p) a) := by
  induction p generalizing Γ with
  | nil => simp [checkDerivation]
  | cons x xs ih => simp [checkDerivation, ih, List.append_assoc, Bool.and_assoc]

theorem checkDerivation_sound (h : checkDerivation I b Γ p = true) :
    Derivation (FragCalc.H I b Empty) Γ p := by
  induction p generalizing Γ with
  | nil => exact .nil
  | cons a p ih =>
    rw [checkDerivation, Bool.and_eq_true] at h
    exact (Derivation.single (checkStep_iff.mp h.1)).append (ih h.2)

theorem checkDerivation_complete (h : Derivation (FragCalc.H I b Empty) Γ p) :
    checkDerivation I b Γ p = true := by
  induction h with
  | nil => rfl
  | snoc d s ih =>
    rw [checkDerivation_snoc, Bool.and_eq_true]
    exact ⟨ih, checkStep_iff.mpr s⟩

theorem checkDerivation_iff :
    checkDerivation I b Γ p = true ↔ Derivation (FragCalc.H I b Empty) Γ p :=
  ⟨checkDerivation_sound, checkDerivation_complete⟩

/-- Check a proof with no initial context and a prescribed last line. -/
def checkProof (I : Fm → Bool) (b p : List Fm) (a : Fm) : Bool :=
  checkDerivation I b [] p && decide (p.getLast? = some a)

theorem checkProof_iff :
    checkProof I b p a = true ↔ ∃ q, p = q ++ [a] ∧ Derivation (FragCalc.H I b Empty) [] p := by
  simp only [checkProof, Bool.and_eq_true, checkDerivation_iff, decide_eq_true_eq,
    List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨hp, q, hq⟩
    exact ⟨q, hq, hp⟩
  · rintro ⟨q, hq, hp⟩
    exact ⟨hp, q, hq⟩

theorem provable_iff : FragCalc.Provable I b a ↔ ∃ p, checkProof I b p a = true := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨_, checkProof_iff.mpr ⟨q, rfl, hq⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨q, rfl, hq⟩ := checkProof_iff.mp hp
    exact ⟨q, hq⟩

section Numerical
/-- The number `n` encodes a nonempty derivation whose last line has code `a`. -/
def Check (I : Fm → Bool) (b : List Fm) (n a : Nat) : Prop :=
  ∃ (p : List Fm) (A : Fm), proofCode (p ++ [A]) = n ∧ code A = a ∧
    Derivation (FragCalc.H I b Empty) [] (p ++ [A])

variable {A : Fm} {p : Nat}

theorem check_code_iff : Check I b p (code A) ↔
    ∃ r, proofCode (r ++ [A]) = p ∧ Derivation (FragCalc.H I b Empty) [] (r ++ [A]) := by
  constructor
  · rintro ⟨r, C, he, hc, hd⟩
    have h := code_inj hc
    subst C
    exact ⟨r, he, hd⟩
  · rintro ⟨r, he, hd⟩
    exact ⟨r, A, he, rfl, hd⟩

theorem provable_iff_check : FragCalc.Provable I b A ↔ ∃ p, Check I b p (code A) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨proofCode (r ++ [A]), r, A, rfl, rfl, hr⟩
  · rintro ⟨p, hp⟩
    obtain ⟨r, _, hr⟩ := check_code_iff.mp hp
    exact ⟨r, hr⟩

variable {a a' : Nat}

/-- Check whether `p` is the code of a proof whose final formula has code `a`. -/
def checkCode (I : Fm → Bool) (b : List Fm) (p a : Nat) : Bool :=
  match decodeProof p, decodeFormula a with
  | some r, some C => checkProof I b r C
  | _, _ => false

@[simp] theorem checkCode_encode (I : Fm → Bool) (b r : List Fm) (A : Fm) :
    checkCode I b (proofCode r) (code A) = checkProof I b r A := by
  simp only [checkCode, decodeProof_code, decodeFormula_code]

theorem checkCode_iff : checkCode I b p a = true ↔ Check I b p a := by
  constructor
  · intro h
    cases hp : decodeProof p with
    | none => simp [checkCode, hp] at h
    | some r =>
      cases ha : decodeFormula a with
      | none => simp [checkCode, hp, ha] at h
      | some C =>
        simp only [checkCode, hp, ha] at h
        obtain ⟨q, rfl, hd⟩ := checkProof_iff.mp h
        exact ⟨q, C, decodeProof_iff.mp hp, decodeFormula_iff.mp ha, hd⟩
  · rintro ⟨q, C, rfl, rfl, hd⟩
    rw [checkCode_encode]
    exact checkProof_iff.mpr ⟨q, rfl, hd⟩

theorem checkCode_unique (h : checkCode I b p a = true) (h' : checkCode I b p a' = true) :
    a = a' := by
  obtain ⟨r, C, hp, rfl, _⟩ := checkCode_iff.mp h
  obtain ⟨r', C', hp', rfl, _⟩ := checkCode_iff.mp h'
  have he := proofCode_inj (hp.trans hp'.symm)
  have hc := congrArg List.getLast? he
  simp at hc
  exact congrArg code hc

/-- The final formula has strictly fewer bits than the entire proof. -/
theorem checkCode_lt (h : checkCode I b p a = true) : a < p := by
  obtain ⟨q, C, rfl, rfl, _⟩ := checkCode_iff.mp h
  apply Nat.lt_of_lt_of_le (code_bounds C).2
  apply Nat.le_trans _ (Bound.proofCode_cost (q ++ [C])).1
  apply Nat.pow_le_pow_right (by decide)
  rw [Replay.cost_append, Replay.cost_single, weight]
  omega

theorem provable_iff_code : FragCalc.Provable I b A ↔ ∃ p, checkCode I b p (code A) = true := by
  simp only [checkCode_iff, provable_iff_check]

instance (I : Fm → Bool) (b : List Fm) (p a : Nat) : Decidable (Check I b p a) :=
  decidable_of_iff (checkCode I b p a = true) checkCode_iff


/-- Specialisation recovers the original proof relation on every input,
    including malformed and empty proof strings. -/
theorem checkCode_bounded (b : List Fm) (p a : Nat) :
    checkCode Form.bounded b p a = Checker.checkCode b p a := by
  apply Bool.eq_iff_iff.mpr
  rw [checkCode_iff, Checker.checkCode_iff, Check, Bound.Check, FragCalc.H_bounded]

end Numerical

end SIT.FragCheck
