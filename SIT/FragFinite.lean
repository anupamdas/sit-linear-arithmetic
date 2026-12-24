import SIT.FragCalc
import SIT.Bound

/-!
# Finite support, preserving the literal unshared proof

This file makes no claim about the representation of the checker in a
nonstandard model. All derivations here have ordinary Lean lists of lines.
There are four copies of the induction matrix in its axiom. Consequently
a checker that includes the bounded matrices through length log₂(p)/16
accepts every original H proof of code p, with exactly the same code.
-/

namespace SIT.FragFinite
open Replay Form Words

variable {P : Type} {b : List Fm} {A : Form P} {Γ p : List (Form P)}
  {ι κ : Fm → Bool}

theorem embed_len (a : Fm) : (a.embed : Form P).len = a.len := by
  unfold Form.embed
  induction a with
  | hole i => cases i
  | _ => simp_all [Form.subst,Form.len]

theorem printed_four (a : Fm) : 4 * a.len ≤ (a.inductionAx.embed : Form P).len := by
  rw [embed_len]
  simp only [inductionAx, conj, Form.eq, Form.len]
  omega

/-- Each selected induction axiom costs at least four times the length of
its matrix. No proof duplication or translation of lines is needed. -/
theorem ax_transfer (h : FragCalc.Ax ι b P A)
    (select : ∀ a : Fm, ι a = true → 4 * a.len ≤ A.len → κ a = true) :
    FragCalc.Ax κ b P A := by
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
  | den _ _ hd => exact .den _ _ hd
  | ax12 => exact .ax12 _ _ _
  | congr c => exact .congr c _ _
  | holeCong i => exact .holeCong i _ _
  | holeVac i _ _ hn => exact .holeVac i _ _ hn
  | atomVac _ _ hn => exact .atomVac _ _ hn
  | bd _ _ _ hn => exact .bd _ _ _ hn
  | basic a ha => exact .basic a ha
  | ind a ha hw hf => exact .ind a (select a ha (printed_four a)) hw hf

/-- Transfer using only inclusion up to the *printed* size of this proof.
The hypotheses Γ are retained literally. -/
theorem transfer (d : Derivation (FragCalc.H ι b P) Γ p)
    (select : ∀ a : Fm, ι a = true → 4 * a.len ≤ cost weight p → κ a = true) :
    Derivation (FragCalc.H κ b P) Γ p := by
  induction d with
  | nil => exact .nil
  | @snoc p A _ st ih =>
    rw [cost_append,cost_single,weight] at select
    apply (ih (fun a ha h => select a ha (by omega))).snoc
    cases st with
    | ax h => exact .ax (ax_transfer h (fun a ha hl => select a ha (by omega)))
    | mp x y => exact .mp x y
    | gen x h => exact .gen x h

/-- The source list can include finitely many auxiliary letters. -/
theorem from_original (d : Derivation (H b P) Γ p)
    (select : ∀ a : Fm, a.bounded = true → 4 * a.len ≤ cost weight p → ι a = true) :
    Derivation (FragCalc.H ι b P) Γ p := by
  rw [← FragCalc.H_bounded] at d
  exact transfer d select

theorem to_original (d : Derivation (FragCalc.H ι b P) Γ p)
    (sub : ∀ a : Fm, ι a = true → a.bounded = true) :
    Derivation (H b P) Γ p := by
  rw [← FragCalc.H_bounded]
  exact FragCalc.derivation_mono d sub (fun _ h => h)

theorem cost_bits (r : List Fm) : (proofCode r).log2 = 4 * cost weight r := by
  rw [proofCode,pack_log2,proofWord_length,Bound.cost_eq]

/-- A literal proof whose code is n needs only matrices of length at most
⌊log₂ n / 16⌋. Four bits per symbol and four printed copies per matrix. -/
theorem by_code {r : List Fm} {n : Nat}
    (d : Derivation (H b Empty) [] r) (eq : proofCode r = n)
    (select : ∀ a : Fm, a.bounded = true → a.len ≤ n.log2 / 16 → ι a = true) :
    Derivation (FragCalc.H ι b Empty) [] r := by
  subst n
  rw [cost_bits] at select
  exact from_original d (fun a ha hl => select a ha (by omega))

/-- The family of finite fragments need only cover each permitted
matrix at some threshold. There is no requirement that the family be
decidable uniformly in the threshold. -/
theorem finite_support (d : Derivation (FragCalc.H ι b P) Γ p)
    (family : Nat → Fm → Bool)
    (cover : ∀ a, ι a = true → ∃ n, ∀ i ≥ n, family i a = true) :
    ∃ n, ∀ i ≥ n, Derivation (FragCalc.H (family i) b P) Γ p := by
  induction d with
  | nil => exact ⟨0,fun _ _ => .nil⟩
  | snoc _ st ih =>
    obtain ⟨n,h⟩ := ih
    cases st with
    | gen x hx => exact ⟨n,fun i hi => (h i hi).snoc (.gen x hx)⟩
    | mp x y => exact ⟨n,fun i hi => (h i hi).snoc (.mp x y)⟩
    | ax hA =>
      change FragCalc.Ax ι b P _ at hA
      cases hA with
      | ind a ha hw hf =>
        obtain ⟨k,hk⟩ := cover a ha
        exact ⟨max n k,fun i hi =>
          (h i (by omega)).snoc (.ax (.ind a (hk i (by omega)) hw hf))⟩
      | k => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.k _ _))⟩
      | s => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.s _ _ _))⟩
      | cl => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.cl _ _))⟩
      | iL => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.iL _ _))⟩
      | iR => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.iR _ _))⟩
      | iI => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.iI _ _))⟩
      | dist => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.dist _ _ _))⟩
      | t => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.t _ _))⟩
      | four => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.four _ _))⟩
      | five => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.five _ _))⟩
      | comm => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.comm _ _ _))⟩
      | eqRefl => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.eqRefl _))⟩
      | eqSymm => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.eqSymm _ _))⟩
      | eqTrans => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.eqTrans _ _ _))⟩
      | den _ _ hd => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.den _ _ hd))⟩
      | ax12 => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.ax12 _ _ _))⟩
      | congr c => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.congr c _ _))⟩
      | holeCong j => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.holeCong j _ _))⟩
      | holeVac j _ _ hv => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.holeVac j _ _ hv))⟩
      | atomVac _ _ hv => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.atomVac _ _ hv))⟩
      | bd _ _ _ hv => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.bd _ _ _ hv))⟩
      | basic a ha => exact ⟨n,fun i hi => (h i hi).snoc (.ax (.basic a ha))⟩

end SIT.FragFinite
