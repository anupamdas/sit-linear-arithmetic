import SIT.Validity

/-!
# Hilbert calculus with a parameterised induction class

The judgment uses the original formulas, unary names, and ordinary
unshared derivations. The only scheme varied here is induction. Its
matrix is always well formed and has no auxiliary letters or name 1.
-/
namespace SIT.FragCalc
open Form Replay Semantics

def Induction {D : Type} (ι : Fm → Bool) (M : Str D) : Prop :=
  ∀ a : Fm, ι a = true → a.WF → 1 ∉ a.vars → M.Valid a.inductionAx

variable {ι : Fm → Bool}

inductive Ax (admitInd : Fm → Bool) (b : List Fm) (P : Type) : Form P → Prop where
  | k (A B) : Ax admitInd b P (imp A (imp B A))
  | s (A B C) : Ax admitInd b P (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))
  | cl (A B) : Ax admitInd b P (imp (imp (neg A) (neg B)) (imp B A))
  | iL (A B) : Ax admitInd b P (imp (iff A B) (imp A B))
  | iR (A B) : Ax admitInd b P (imp (iff A B) (imp B A))
  | iI (A B) : Ax admitInd b P (imp (imp A B) (imp (imp B A) (iff A B)))
  | dist (x A B) : Ax admitInd b P (imp (all x (imp A B)) (imp (all x A) (all x B)))
  | t (x A) : Ax admitInd b P (imp (all x A) A)
  | four (x A) : Ax admitInd b P (imp (all x A) (all x (all x A)))
  | comm (x y A) : Ax admitInd b P (imp (all x (all y A)) (all y (all x A)))
  | five (x A) : Ax admitInd b P (imp (neg (all x A)) (all x (neg (all x A))))
  | eqRefl (x) : Ax admitInd b P (eq x x)
  | eqSymm (x y) : Ax admitInd b P (imp (eq x y) (eq y x))
  | eqTrans (x y z) : Ax admitInd b P (imp (eq x y) (imp (eq y z) (eq x z)))
  | den (x y) (h : x ≠ y) : Ax admitInd b P (ex x (eq x y))
  | ax12 (x y A) : Ax admitInd b P (imp (eq x y) (imp (all y A) (all x (imp (eq x y) A))))
  | congr (c : Coord) (x y) :
    Ax admitInd b P (imp (eq x y) (imp (atom (c.fill x)) (atom (c.fill y))))
  | holeCong (i : P) (x y) : Ax admitInd b P (imp (eq x y) (imp (hole i x) (hole i y)))
  | atomVac (a : Atom) (x : Nat) (h : x ∉ a.vars) : Ax admitInd b P (imp (atom a) (all x (atom a)))
  | holeVac (i : P) (x w : Nat) (h : w ≠ x) : Ax admitInd b P (imp (hole i x) (all w (hole i x)))
  | bd (x y A) (h : x ≠ y) : Ax admitInd b P (iff (Form.bd x y A) (all x (imp (atom (.le x y)) A)))
  | basic (a : Fm) (h : a ∈ b) : Ax admitInd b P a.embed
  | ind (a : Fm) (hb : admitInd a = true) (hw : a.WF) (hf : 1 ∉ a.vars) : Ax admitInd b P a.inductionAx.embed

def H (admitInd : Fm → Bool) (b : List Fm) (P : Type) : Calculus (Form P) Nat :=
  ⟨Ax admitInd b P, imp, all, fun h => Form.imp.inj h⟩

variable {P : Type} {b : List Fm} {A B : Form P}

def Provable (admitInd : Fm → Bool) (b : List Fm) (a : Form P) : Prop :=
  ∃ p, Derivation (H admitInd b P) [] (p ++ [a])

theorem Provable.ax (h : Ax ι b P A) : Provable ι b A :=
  ⟨[], Derivation.single (.ax h)⟩

theorem Provable.mp (h : Provable ι b (A.imp B)) (ha : Provable ι b A) : Provable ι b B := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := ha
  refine ⟨_, (hp.append_independent hq).snoc (.mp (a := A) (by simp) ?_)⟩
  simp [H]

theorem Provable.gen (x : Nat) (h : Provable ι b A) : Provable ι b (all x A) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_, hp.snoc (.gen x (a := A) (by simp))⟩


variable {w : Nat} {R : Type}

theorem hilbert (ι : Fm → Bool) (b : List Fm) (P : Type) : HProp.Core (@Provable P ι b) where
  k A B := .ax (.k A B)
  s A B C := .ax (.s A B C)
  mp := Provable.mp
  cl A B := .ax (.cl A B)

namespace Provable

theorem absurd (A B : Form P) : Provable ι b (A.neg.imp (A.imp B)) :=
  (hilbert ι b P).absurd A B

theorem cp (A B : Form P) : Provable ι b ((A.imp B).imp (B.neg.imp A.neg)) :=
  (hilbert ι b P).cp A B

theorem casesImp (A B C : Form P) :
    Provable ι b ((A.neg.imp C).imp ((B.imp C).imp ((A.imp B).imp C))) :=
  (hilbert ι b P).casesImp A B C

end Provable

theorem hilbertModal (ι : Fm → Bool) (b : List Fm) (P : Type) : HProp.Modal (@Provable P ι b) where
  toCore := hilbert ι b P
  gen x _ h := Provable.gen x h
  dist x A B := .ax (.dist x A B)
  t x A := .ax (.t x A)
  four x A := .ax (.four x A)
  comm x y A := .ax (.comm x y A)
  five x A := .ax (.five x A)
  iL A B := .ax (.iL A B)
  iR A B := .ax (.iR A B)
  iI A B := .ax (.iI A B)
  atomVac a x h := .ax (.atomVac a x h)
  bd x y A h := .ax (.bd x y A h)

theorem Provable.vac_subst {A : Form R} (f : R → Nat → Form P)
    (hwf : A.WF) (hs : A.Fresh w)
    (hv : ∀ i z, w ≠ z → Provable ι b ((f i z).imp (.all w (f i z)))) :
    Provable ι b ((A.subst f).imp (.all w (A.subst f))) :=
  (hilbertModal ι b P).vac_subst f hwf hs hv

theorem Provable.vac_of_fresh {A : Form P} (hwf : A.WF) (hs : A.Fresh w) :
    Provable ι b (A.imp (.all w A)) := by
  simpa only [Form.subst_hole_id] using
    (Provable.vac_subst (ι := ι) (b := b) (P := P) (fun i z => .hole i z) hwf hs
      (fun i z h => .ax (.holeVac i z w h)))


theorem Ax.mono {κ : Fm → Bool} {c : List Fm}
    (h : Ax ι b P A) (i : ∀ a, ι a = true → κ a = true)
    (sub : ∀ a ∈ b, a ∈ c) : Ax κ c P A := by
  cases h with
  | k => exact .k _ _
  | s => exact .s _ _ _
  | cl => exact .cl _ _
  | iL => exact .iL _ _
  | iR => exact .iR _ _
  | iI => exact .iI _ _
  | dist => exact .dist _ _ _
  | t => exact .t _ _
  | four => exact .four _ _
  | five => exact .five _ _
  | comm => exact .comm _ _ _
  | eqRefl => exact .eqRefl _
  | eqSymm => exact .eqSymm _ _
  | eqTrans => exact .eqTrans _ _ _
  | den _ _ h => exact .den _ _ h
  | ax12 => exact .ax12 _ _ _
  | congr c => exact .congr c _ _
  | holeCong i => exact .holeCong i _ _
  | holeVac i _ _ h => exact .holeVac i _ _ h
  | atomVac _ _ h => exact .atomVac _ _ h
  | bd _ _ _ h => exact .bd _ _ _ h
  | basic a h => exact .basic a (sub _ h)
  | ind a hi hw hf => exact .ind a (i _ hi) hw hf

theorem ax_bounded : Ax Form.bounded b P A ↔ SIT.Ax b P A := by
  constructor
  · intro h
    cases h with
    | k => exact .k _ _
    | s => exact .s _ _ _
    | cl => exact .cl _ _
    | iL => exact .iL _ _
    | iR => exact .iR _ _
    | iI => exact .iI _ _
    | dist => exact .dist _ _ _
    | t => exact .t _ _
    | four => exact .four _ _
    | five => exact .five _ _
    | comm => exact .comm _ _ _
    | eqRefl => exact .eqRefl _
    | eqSymm => exact .eqSymm _ _
    | eqTrans => exact .eqTrans _ _ _
    | den _ _ h => exact .den _ _ h
    | ax12 => exact .ax12 _ _ _
    | congr c => exact .congr c _ _
    | holeCong i => exact .holeCong i _ _
    | holeVac i _ _ h => exact .holeVac i _ _ h
    | atomVac _ _ h => exact .atomVac _ _ h
    | bd _ _ _ h => exact .bd _ _ _ h
    | basic a h => exact .basic a h
    | ind a hi _ hf => exact .ind a hi hf
  · intro h
    cases h with
    | k => exact .k _ _
    | s => exact .s _ _ _
    | cl => exact .cl _ _
    | iL => exact .iL _ _
    | iR => exact .iR _ _
    | iI => exact .iI _ _
    | dist => exact .dist _ _ _
    | t => exact .t _ _
    | four => exact .four _ _
    | five => exact .five _ _
    | comm => exact .comm _ _ _
    | eqRefl => exact .eqRefl _
    | eqSymm => exact .eqSymm _ _
    | eqTrans => exact .eqTrans _ _ _
    | den _ _ h => exact .den _ _ h
    | ax12 => exact .ax12 _ _ _
    | congr c => exact .congr c _ _
    | holeCong i => exact .holeCong i _ _
    | holeVac i _ _ h => exact .holeVac i _ _ h
    | atomVac _ _ h => exact .atomVac _ _ h
    | bd _ _ _ h => exact .bd _ _ _ h
    | basic a h => exact .basic a h
    | ind a hi hf => exact .ind a hi (bounded_wf hi) hf

theorem H_bounded (b : List Fm) (P : Type) : H Form.bounded b P = SIT.H b P := by
  have eq : Ax Form.bounded b P = SIT.Ax b P := funext (fun _ => propext ax_bounded)
  unfold H SIT.H
  rw [eq]

theorem provable_bounded : Provable Form.bounded b A ↔ SIT.Provable b A := by
  unfold Provable SIT.Provable
  rw [H_bounded]

theorem induction_bounded {D : Type} {M : Str D} :
    Induction Form.bounded M ↔ M.Induction :=
  ⟨fun h a ha => h a ha (bounded_wf ha), fun h a ha _ => h a ha⟩

theorem derivation_mono {κ : Fm → Bool} {c : List Fm} {Γ p : List (Form P)}
    (d : Derivation (H ι b P) Γ p) (i : ∀ a, ι a = true → κ a = true)
    (sub : ∀ a ∈ b, a ∈ c) : Derivation (H κ c P) Γ p := by
  induction d with
  | nil => exact .nil
  | snoc _ st ih =>
    apply ih.snoc
    cases st with
    | ax h => exact .ax (Ax.mono h i sub)
    | mp x y => exact .mp x y
    | gen x h => exact .gen x h

theorem Provable.mono {κ : Fm → Bool} {c : List Fm}
    (h : Provable ι b A) (i : ∀ a, ι a = true → κ a = true)
    (sub : ∀ a ∈ b, a ∈ c) : Provable κ c A := by
  obtain ⟨p,d⟩ := h
  exact ⟨p,derivation_mono d i sub⟩

private def good : Fm → Bool
  | .atom _ => true
  | .hole i _ => nomatch i
  | .neg a | .all _ a => good a
  | .imp a b | .iff a b => good a && good b
  | .bd x y a => (x != y) && good a

private theorem good_iff (a : Fm) : good a = true ↔ a.WF := by
  induction a with
  | hole i => cases i
  | _ => simp_all [good, WF]

private theorem base_good : Arithmetic.base.all good = true := by decide


theorem base_wf : ∀ z ∈ Arithmetic.base, z.WF :=
  fun z hz => (good_iff z).mp (List.all_eq_true.mp base_good z hz)

end SIT.FragCalc
