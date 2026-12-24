import SIT.Hilbert

/-!
# Executable checking of unannotated Hilbert proofs

A candidate generator reads the arguments of a schema at selected positions
in the input and rebuilds an instance. Its subtype ensures that the result
is an axiom. A separate equality test enforces agreement at every position,
including repeated occurrences of a schematic variable. Congruence has up to
three candidates, one per coordinate. All other generators have at most one.
-/

namespace SIT.Checker
open Form Replay

private abbrev Certified (b : List Fm) := {a : Fm // Ax b Empty a}
private abbrev Generator (b : List Fm) := Fm → List (Certified b)

section Candidates
variable (b : List Fm)

private def mkK : Generator b
  | .imp A (.imp B _) => [⟨_, .k A B⟩]
  | _ => []

private def mkS : Generator b
  | .imp (.imp A (.imp B C)) _ => [⟨_, .s A B C⟩]
  | _ => []

private def mkCl : Generator b
  | .imp (.imp (.neg A) (.neg B)) _ => [⟨_, .cl A B⟩]
  | _ => []

private def mkIL : Generator b
  | .imp (.iff A B) _ => [⟨_, .iL A B⟩]
  | _ => []

private def mkIR : Generator b
  | .imp (.iff A B) _ => [⟨_, .iR A B⟩]
  | _ => []

private def mkII : Generator b
  | .imp (.imp A B) _ => [⟨_, .iI A B⟩]
  | _ => []

private def mkDist : Generator b
  | .imp (.all x (.imp A B)) _ => [⟨_, .dist x A B⟩]
  | _ => []

private def mkT : Generator b
  | .imp (.all x A) _ => [⟨_, .t x A⟩]
  | _ => []

private def mkFour : Generator b
  | .imp (.all x A) _ => [⟨_, .four x A⟩]
  | _ => []

private def mkComm : Generator b
  | .imp (.all x (.all y A)) _ => [⟨_, .comm x y A⟩]
  | _ => []

private def mkFive : Generator b
  | .imp (.neg (.all x A)) _ => [⟨_, .five x A⟩]
  | _ => []

private def mkRefl : Generator b
  | .atom (.eq x _) => [⟨_, .eqRefl x⟩]
  | _ => []

private def mkSymm : Generator b
  | .imp (.atom (.eq x y)) _ => [⟨_, .eqSymm x y⟩]
  | _ => []

private def mkTrans : Generator b
  | .imp (.atom (.eq x y)) (.imp (.atom (.eq _ z)) _) =>
    [⟨_, .eqTrans x y z⟩]
  | _ => []

private def mkDen : Generator b
  | .neg (.all x (.neg (.atom (.eq _ y)))) =>
    if h : x ≠ y then [⟨_, .den x y h⟩] else []
  | _ => []

private def mkAx12 : Generator b
  | .imp (.atom (.eq x y)) (.imp (.all _ A) _) => [⟨_, .ax12 x y A⟩]
  | _ => []

private def coords : Atom → List Coord
  | .eq .. => []
  | .zero _ => [.zero]
  | .succ x y => [.succL y, .succR x]
  | .le x y => [.leL y, .leR x]
  | .add x y z => [.addL y z, .addM x z, .addR x y]
  | .mul x y z => [.mulL y z, .mulM x z, .mulR x y]

private theorem mem_coords (c : Coord) (x : Nat) : c ∈ coords (c.fill x) := by
  cases c <;> simp [coords, Coord.fill]

private def mkCong : Generator b
  | .imp (.atom (.eq x y)) (.imp (.atom a) _) =>
    (coords a).map fun c => ⟨_, .congr c x y⟩
  | _ => []

private def mkVac : Generator b
  | .imp (.atom a) (.all x _) =>
    if h : x ∉ a.vars then [⟨_, .atomVac a x h⟩] else []
  | _ => []

private def mkBd : Generator b
  | .iff (.bd x y A) _ =>
    if h : x ≠ y then [⟨_, .bd x y A h⟩] else []
  | _ => []

private def mkBasic (a : Fm) : List (Certified b) :=
  if h : a ∈ b then
    [⟨a, by simpa using (Ax.basic (P := Empty) a h)⟩]
  else []

private def mkInd : Generator b
  | .imp _ (.all 0 A) =>
    if h : A.bounded = true ∧ 1 ∉ A.vars then
      [⟨A.inductionAx, by simpa using (Ax.ind (b := b) (P := Empty) A h.1 h.2)⟩]
    else []
  | _ => []

private def generators : List (Generator b) :=
  [mkK b, mkS b, mkCl b, mkIL b, mkIR b, mkII b, mkDist b, mkT b, mkFour b,
   mkComm b, mkFive b, mkRefl b, mkSymm b, mkTrans b, mkDen b, mkAx12 b,
   mkCong b, mkVac b, mkBd b, mkBasic b, mkInd b]

end Candidates

variable {b Γ p : List Fm} {a : Fm}

/-- Check a single axiom instance over the finite base `b`. -/
def checkAx (b : List Fm) (a : Fm) : Bool :=
  (generators b).any fun g => (g a).any fun t => decide (t.val = a)

theorem checkAx_sound (h : checkAx b a = true) : Ax b Empty a := by
  simp only [checkAx, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, _, t, _, rfl⟩ := h
  exact t.property

private theorem by_candidate (g : Generator b) (hg : g ∈ generators b)
    (h : ∃ t ∈ g a, t.val = a) : checkAx b a = true := by
  simp only [checkAx, List.any_eq_true, decide_eq_true_eq]
  exact ⟨g, hg, h⟩

theorem checkAx_complete (h : Ax b Empty a) : checkAx b a = true := by
  cases h with
  | k => apply by_candidate (mkK b) (by simp [generators]); simp [mkK]
  | s => apply by_candidate (mkS b) (by simp [generators]); simp [mkS]
  | cl => apply by_candidate (mkCl b) (by simp [generators]); simp [mkCl]
  | iL => apply by_candidate (mkIL b) (by simp [generators]); simp [mkIL]
  | iR => apply by_candidate (mkIR b) (by simp [generators]); simp [mkIR]
  | iI => apply by_candidate (mkII b) (by simp [generators]); simp [mkII]
  | dist => apply by_candidate (mkDist b) (by simp [generators]); simp [mkDist]
  | t => apply by_candidate (mkT b) (by simp [generators]); simp [mkT]
  | four => apply by_candidate (mkFour b) (by simp [generators]); simp [mkFour]
  | comm => apply by_candidate (mkComm b) (by simp [generators]); simp [mkComm]
  | five => apply by_candidate (mkFive b) (by simp [generators]); simp [mkFive]
  | eqRefl => apply by_candidate (mkRefl b) (by simp [generators]); simp [eq, mkRefl]
  | eqSymm => apply by_candidate (mkSymm b) (by simp [generators]); simp [eq, mkSymm]
  | eqTrans => apply by_candidate (mkTrans b) (by simp [generators]); simp [eq, mkTrans]
  | den x y hxy =>
    apply by_candidate (mkDen b) (by simp [generators])
    simp [ex, eq, mkDen, hxy]
  | ax12 => apply by_candidate (mkAx12 b) (by simp [generators]); simp [eq, mkAx12]
  | congr c x y =>
    apply by_candidate (mkCong b) (by simp [generators])
    unfold eq
    rw [mkCong]
    exact ⟨⟨_, .congr c x y⟩, List.mem_map.mpr ⟨c, mem_coords c x, rfl⟩, rfl⟩
  | holeCong i => cases i
  | atomVac a x hx =>
    apply by_candidate (mkVac b) (by simp [generators])
    simp [mkVac, hx]
  | holeVac i => cases i
  | bd x y A hxy =>
    apply by_candidate (mkBd b) (by simp [generators])
    simp [mkBd, hxy]
  | basic a ha =>
    rw [embed_empty]
    apply by_candidate (mkBasic b) (by simp [generators])
    simp [mkBasic, ha]
  | ind A hb hf =>
    rw [embed_empty]
    apply by_candidate (mkInd b) (by simp [generators])
    simp [inductionAx, mkInd, hb, hf]

theorem checkAx_iff : checkAx b a = true ↔ Ax b Empty a :=
  ⟨checkAx_sound, checkAx_complete⟩

/-! ## Inference rules and chronological proofs -/

/-- Look up the antecedent only for implications ending in the current line. -/
def checkMP (Γ : List Fm) (a : Fm) : Bool :=
  Γ.any fun
    | .imp A B => decide (B = a) && decide (A ∈ Γ)
    | _ => false

theorem checkMP_iff : checkMP Γ a = true ↔ ∃ A ∈ Γ, A.imp a ∈ Γ := by
  rw [checkMP, List.any_eq_true]
  constructor
  · rintro ⟨C, hc, ht⟩
    split at ht
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨rfl, ha⟩ := ht
      exact ⟨_, ha, hc⟩
    · contradiction
  · rintro ⟨A, ha, hi⟩
    exact ⟨_, hi, by simp [ha]⟩

def checkGen (Γ : List Fm) : Fm → Bool
  | .all _ A => decide (A ∈ Γ)
  | _ => false

def checkStep (b Γ : List Fm) (a : Fm) : Bool :=
  checkAx b a || checkMP Γ a || checkGen Γ a

theorem checkStep_iff : checkStep b Γ a = true ↔ Step (H b Empty) Γ a := by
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
def checkDerivation (b Γ : List Fm) : List Fm → Bool
  | [] => true
  | a :: p => checkStep b Γ a && checkDerivation b (Γ ++ [a]) p

theorem checkDerivation_snoc (b Γ p : List Fm) (a : Fm) :
    checkDerivation b Γ (p ++ [a]) =
      (checkDerivation b Γ p && checkStep b (Γ ++ p) a) := by
  induction p generalizing Γ with
  | nil => simp [checkDerivation]
  | cons x xs ih => simp [checkDerivation, ih, List.append_assoc, Bool.and_assoc]

theorem checkDerivation_sound (h : checkDerivation b Γ p = true) :
    Derivation (H b Empty) Γ p := by
  induction p generalizing Γ with
  | nil => exact .nil
  | cons a p ih =>
    rw [checkDerivation, Bool.and_eq_true] at h
    exact (Derivation.single (checkStep_iff.mp h.1)).append (ih h.2)

theorem checkDerivation_complete (h : Derivation (H b Empty) Γ p) :
    checkDerivation b Γ p = true := by
  induction h with
  | nil => rfl
  | snoc d s ih =>
    rw [checkDerivation_snoc, Bool.and_eq_true]
    exact ⟨ih, checkStep_iff.mpr s⟩

theorem checkDerivation_iff :
    checkDerivation b Γ p = true ↔ Derivation (H b Empty) Γ p :=
  ⟨checkDerivation_sound, checkDerivation_complete⟩

/-- Check a proof with no initial context and a prescribed last line. -/
def checkProof (b p : List Fm) (a : Fm) : Bool :=
  checkDerivation b [] p && decide (p.getLast? = some a)

theorem checkProof_iff :
    checkProof b p a = true ↔ ∃ q, p = q ++ [a] ∧ Derivation (H b Empty) [] p := by
  simp only [checkProof, Bool.and_eq_true, checkDerivation_iff, decide_eq_true_eq,
    List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨hp, q, hq⟩
    exact ⟨q, hq, hp⟩
  · rintro ⟨q, hq, hp⟩
    exact ⟨hp, q, hq⟩

theorem provable_iff : Provable b a ↔ ∃ p, checkProof b p a = true := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨_, checkProof_iff.mpr ⟨q, rfl, hq⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨q, rfl, hq⟩ := checkProof_iff.mp hp
    exact ⟨q, hq⟩

instance (b : List Fm) (a : Fm) : Decidable (Ax b Empty a) :=
  decidable_of_iff (checkAx b a = true) checkAx_iff

instance (b Γ : List Fm) (a : Fm) : Decidable (Step (H b Empty) Γ a) :=
  decidable_of_iff (checkStep b Γ a = true) checkStep_iff

instance (b Γ p : List Fm) : Decidable (Derivation (H b Empty) Γ p) :=
  decidable_of_iff (checkDerivation b Γ p = true) checkDerivation_iff

end SIT.Checker
