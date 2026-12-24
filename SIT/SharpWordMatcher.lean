import SIT.SharpWordGuards
import SIT.SharpCounted

/-! # The actual Hilbert axiom matcher only needs printed slots -/
namespace SIT.Sharp.Matcher
open Semantics FragDef
open FragCheck.Pattern (uses printed guarded all_guarded Occurs test)
open ModelSchema (Kind Expr Query extend axioms)

variable {m : World}

theorem occurs_code {a w : m.R.Word} (h : Occurs m.stream a w) :
    m.M.le a.code w.code := by
  obtain ⟨l,r,rfl⟩ := h
  exact m.R.trans (FragWord.Word.left_le_cat_code m.ind a r)
    (FragWord.Word.right_le_cat_code m.ind l _)

theorem expr_contains (m : World) (ρ : Nat → m.R.Word) (i : Nat) (e : Expr)
    (h : uses i e = true) : Occurs m.stream (ρ i) (expr m ρ e) := by
  induction e with
  | arg j =>
    obtain rfl := beq_iff_eq.mp (show (i == j) = true from h)
    exact .self _ _
  | lit ts => contradiction
  | tag d e ih => exact (ih h).right (m.R.word [d])
  | cat e f ie jf =>
    rw [uses,Bool.or_eq_true] at h
    rcases h with he|hf
    · exact (ie he).left (expr m ρ f)
    · exact (jf hf).right (expr m ρ e)

theorem run_contains {g : Syntax m} {w : m.R.Word} {ρ : Nat → m.R.Word}
    {i : Nat} {q : Query} (hq : printed i q = true) (h : run g w ρ q) :
    Occurs m.stream (ρ i) w := by
  induction q generalizing i ρ with
  | bind k p ih =>
    rw [run] at h
    obtain ⟨v,_,_,hv⟩ := h
    exact ih (i := i + 1) hq hv
  | either p q ip iq =>
    rw [printed,Bool.and_eq_true] at hq
    rw [run] at h
    exact h.elim (ip hq.1) (iq hq.2)
  | both p q ip iq =>
    rw [printed,Bool.or_eq_true] at hq
    rw [run] at h
    exact hq.elim (fun p => ip p h.1) (fun q => iq q h.2)
  | different i j | basic => contradiction
  | matchWord e =>
    rw [run] at h
    rw [← h]
    exact expr_contains m ρ i e hq

theorem bind_occurs {g : Syntax m} {w : m.R.Word} {ρ : Nat → m.R.Word}
    {k : Kind} {q : Query} (hq : printed 0 q = true) :
    run g w ρ (.bind k q) ↔ ∃ a, Occurs m.stream a w ∧ test g k a ∧ run g w (extend ρ a) q := by
  rw [run]
  constructor
  · rintro ⟨a,_,hk,ha⟩
    exact ⟨a,run_contains hq ha,hk,ha⟩
  · rintro ⟨a,h,hk,ha⟩
    exact ⟨a,occurs_code h,hk,ha⟩

def OnFactors (f : ∀ m : World, m.R.Word → Prop) :=
  ∀ {m : World} {Γ : Ctx m.D} {w : WFn m.h Γ}, Counted m Γ w → Pred m.O Γ (fun x => f m (w x))

structure LocalTests (G : Exam) : Prop where
  form : OnFactors (fun m => (G m).form)
  name : OnFactors (fun m => (G m).name)
  matrix : OnFactors (fun m => (G m).matrix)

variable {G : Exam} {E : Family}

theorem LocalTests.kind (h : LocalTests G) (k : Kind) :
    OnFactors (fun m => test (G m) k) := by
  cases k
  · exact h.name
  · exact h.form
  · exact h.matrix

structure LocalDefined (E : Family) : Prop where
  form : OnFactors (fun m => (E m).form)
  ax : OnFactors (fun m => (E m).ax)
  name : OnFactors (fun m => (E m).name)
  impTag : ∀ (m : World) Γ, WordDef m Γ (fun _ => (E m).impTag)
  allTag : ∀ (m : World) Γ, WordDef m Γ (fun _ => (E m).allTag)

end SIT.Sharp.Matcher
