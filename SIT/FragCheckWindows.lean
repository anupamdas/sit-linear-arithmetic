import SIT.FragCheckModel

/-!
# Limiting ordinary axiom search to substrings

A syntactic check on the fixed Hilbert patterns guarantees that each bound
parameter is actually printed on every successful branch. Consequently even
in a nonstandard model we need only search for values occurring in the
candidate axiom. This replaces a search up to a word code by position scans
as soon as cuts are available.
-/

namespace SIT.FragCheck.Pattern
open Semantics Words FragModal
open ModelSchema (Kind Expr Query extend axioms)

def uses (i : Nat) : Expr → Bool
  | .arg j => i == j
  | .lit _ => false
  | .tag _ e => uses i e
  | .cat e f => uses i e || uses i f

def printed (i : Nat) : Query → Bool
  | .bind _ p => printed (i + 1) p
  | .either p q => printed i p && printed i q
  | .both p q => printed i p || printed i q
  | .different _ _ | .basic => false
  | .matchWord e => uses i e

def guarded : Query → Bool
  | .bind _ p => printed 0 p && guarded p
  | .either p q | .both p q => guarded p && guarded q
  | _ => true

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem all_guarded : guarded axioms = true := by decide

def Occurs {W : Type} (s : Lines.Stream W) (a w : W) : Prop :=
  ∃ l r, w = s.cat l (s.cat a r)

namespace Occurs

variable {W : Type} {s : Lines.Stream W} {a b c : W}

theorem self (s : Lines.Stream W) (a : W) : Occurs s a a :=
  ⟨s.empty,s.empty,by rw [s.leftId,s.rightId]⟩

theorem left (h : Occurs s a b) (c : W) : Occurs s a (s.cat b c) := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨l,s.cat r c,by rw [s.assoc,s.assoc]⟩

theorem right (h : Occurs s a b) (c : W) : Occurs s a (s.cat c b) := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨s.cat c l,r,by rw [s.assoc]⟩

end Occurs

variable {T : Theory} {m : Model T} (hp : T.Positive)

theorem occurs_code {a w : m.R.Word} (h : Occurs (m.stream hp) a w) :
    m.M.le a.code w.code := by
  obtain ⟨l,r,rfl⟩ := h
  exact m.R.trans (FragWord.Word.left_le_cat_code (m.weak hp) a r)
    (FragWord.Word.right_le_cat_code (m.weak hp) l _)

theorem expr_contains (m : Model T) (ρ : Nat → m.R.Word) (i : Nat) (e : Expr)
    (h : uses i e = true) : Occurs (m.stream hp) (ρ i) (expr hp m ρ e) := by
  induction e with
  | arg j =>
    obtain rfl := beq_iff_eq.mp (show (i == j) = true from h)
    exact .self _ _
  | lit ts => contradiction
  | tag d e ih => exact (ih h).right (m.R.word [d])
  | cat e f ie jf =>
    rw [uses,Bool.or_eq_true] at h
    rcases h with he|hf
    · exact (ie he).left (expr hp m ρ f)
    · exact (jf hf).right (expr hp m ρ e)

theorem run_contains {g : Syntax m} {w : m.R.Word} {ρ : Nat → m.R.Word}
    {i : Nat} {q : Query} (hq : printed i q = true) (h : run hp g w ρ q) :
    Occurs (m.stream hp) (ρ i) w := by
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
    exact expr_contains hp m ρ i e hq

theorem bind_occurs {g : Syntax m} {w : m.R.Word} {ρ : Nat → m.R.Word}
    {k : Kind} {q : Query} (hq : printed 0 q = true) :
    run hp g w ρ (.bind k q) ↔
      ∃ a, Occurs (m.stream hp) a w ∧ test g k a ∧ run hp g w (extend ρ a) q := by
  rw [run]
  constructor
  · rintro ⟨a,_,hk,ha⟩
    exact ⟨a,run_contains hp hq ha,hk,ha⟩
  · rintro ⟨a,h,hk,ha⟩
    exact ⟨a,occurs_code hp h,hk,ha⟩

end SIT.FragCheck.Pattern
