import SIT.FragFinite
import SIT.FragCheck
import SIT.FragRank
import SIT.OrdinarySIT

/-!
# Restrictions of H and their statements about H

The induction test here has a fixed rank in the original graph language.
The formula inside the eventual theorems still uses OrdinaryH.checker.
No equivalence of proof predicates in nonstandard models is inferred
from agreement on standard inputs.
-/
namespace SIT.FragFinite
open Replay Words Form FragRank
open Arithmetic (base)
variable {P : Type} {b : List Fm} {A : Form P} {Γ p : List (Form P)}
    {i j n a : Nat}

theorem derivation_of_cost (d : Derivation (H b P) Γ p)
    (hi : cost weight p / 4 ≤ i) :
    Derivation (FragCalc.H (test i) b P) Γ p :=
  from_original d (fun _ ha hc => of_len ha (by omega))

theorem provable_iff_eventual :
    Provable b A ↔ ∃ k, ∀ j ≥ k, FragCalc.Provable (test j) b A := by
  constructor
  · rintro ⟨p,d⟩
    exact ⟨_, fun _ h => ⟨p,derivation_of_cost d h⟩⟩
  · rintro ⟨k,h⟩
    obtain ⟨p,d⟩ := h k (Nat.le_refl _)
    exact ⟨p,to_original d (fun _ hb => FragRank.bounded hb)⟩

theorem provable_iff_union :
    Provable b A ↔ ∃ j, FragCalc.Provable (test j) b A := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := provable_iff_eventual.mp h
    exact ⟨k,hk _ (Nat.le_refl _)⟩
  · rintro ⟨_,p,d⟩
    exact ⟨p,to_original d (fun _ hb => FragRank.bounded hb)⟩

theorem checker_mono (h : i ≤ j) (hp : FragCheck.checkCode (test i) b n a = true) :
    FragCheck.checkCode (test j) b n a = true := by
  obtain ⟨r,A,he,hc,hd⟩ := FragCheck.checkCode_iff.mp hp
  exact FragCheck.checkCode_iff.mpr
    ⟨r,A,he,hc,FragCalc.derivation_mono hd (fun _ ha => mono h ha) (fun _ hm => hm)⟩

theorem checker_sub (hp : FragCheck.checkCode (test i) b n a = true) :
    Checker.checkCode b n a = true := by
  obtain ⟨r,A,he,hc,hd⟩ := FragCheck.checkCode_iff.mp hp
  exact Checker.checkCode_iff.mpr
    ⟨r,A,he,hc,to_original hd (fun _ hb => FragRank.bounded hb)⟩

/-- Agreement of the two executable tests, with an explicit cutoff.
The bound depends only on the proof code, even for invalid inputs. -/
theorem checker_eq (b : List Fm) (n a : Nat) (hi : n.log2 / 16 ≤ i) :
    FragCheck.checkCode (test i) b n a = Checker.checkCode b n a := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨checker_sub,fun hp => ?_⟩
  obtain ⟨r,A,he,hc,hd⟩ := Checker.checkCode_iff.mp hp
  exact FragCheck.checkCode_iff.mpr
    ⟨r,A,he,hc,by_code hd he (fun _ hb hl => of_len hb (Nat.le_trans hl hi))⟩

/-- All proof strings through a fixed bit budget, for all target codes. -/
theorem checker_uniform (b : List Fm) (i : Nat) :
    ∀ n < 2^(16*(i+1)), ∀ a,
      FragCheck.checkCode (test i) b n a = Checker.checkCode b n a := by
  intro n hn a
  apply checker_eq
  by_cases e : n = 0
  · simp [e,Nat.log2_zero]
  · have h := (Nat.log2_lt e).mpr hn
    omega

/-- A fixed assertion has a single standard proof code accepted
at every sufficiently high rank. -/
theorem eventually_same_code {A : Fm} (h : Provable b A) :
    ∃ p, Checker.checkCode b p (code A) = true ∧
       ∀ i ≥ p.log2 / 16, FragCheck.checkCode (test i) b p (code A) = true := by
  obtain ⟨p,hp⟩ := Checker.provable_iff_code.mp h
  exact ⟨p,hp,fun _ hi => (checker_eq _ _ _ hi).trans hp⟩

/-- A common fragment suffices for any finite library of fixed theorems,
including proofs in the auxiliary-predicate language. -/
theorem finite_library (L : List (Form P)) (h : ∀ a ∈ L, Provable b a) :
    ∃ k, ∀ j ≥ k, ∀ a ∈ L, FragCalc.Provable (test j) b a := by
  induction L with
  | nil => exact ⟨0,fun _ _ _ h => (List.not_mem_nil h).elim⟩
  | cons a L ih =>
    obtain ⟨k,hk⟩ := provable_iff_eventual.mp (h a (by simp))
    obtain ⟨l,hl⟩ := ih fun y hy => h y (List.mem_cons_of_mem a hy)
    refine ⟨max k l,fun j hj y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h'
    · exact hk j (by omega)
    · exact hl j (by omega) y h'

/-! ## Consequences for the fixed, ordinary H predicate -/
open OrdinaryH

theorem polynomial_about_H (A : Fm) :
    ∃ d k, ∀ j ≥ k,
      FragCalc.Provable (test j) base (UniformB.replaySentence checker A d) := by
  obtain ⟨d,hd⟩ := polynomial A
  exact ⟨d,provable_iff_eventual.mp hd⟩

theorem d3_about_H (A : Fm) :
    ∃ k, ∀ j ≥ k, FragCalc.Provable (test j) base
      (imp (theory.box A) (theory.box (theory.box A))) :=
  provable_iff_eventual.mp (d3 A)

theorem sit_about_H :
    ∃ k, ∀ j ≥ k, FragCalc.Provable (test j) base
      (imp theory.Con (neg (theory.box theory.Con))) :=
  provable_iff_eventual.mp sit

theorem checked_sit_about_H :
    ∃ p, Checker.checkCode base p (code (SITFormula checker)) = true ∧
       ∀ i ≥ p.log2 / 16,
         FragCheck.checkCode (test i) base p (code (SITFormula checker)) = true :=
  eventually_same_code sit

theorem not_con_H (i : Nat) : ¬ FragCalc.Provable (test i) base theory.Con :=
  fun h => consistency_unprovable (provable_iff_union.mpr ⟨i,h⟩)

theorem not_G_H (i : Nat) : ¬ FragCalc.Provable (test i) base theory.G :=
  fun h => g_unprovable (provable_iff_union.mpr ⟨i,h⟩)

theorem consistent (i : Nat) : ¬ FragCalc.Provable (test i) base (bot : Fm) :=
  fun h => Arithmetic.consistent (provable_iff_union.mpr ⟨i,h⟩)

end SIT.FragFinite
