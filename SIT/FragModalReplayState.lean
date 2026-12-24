import SIT.FragCalcPrint
import SIT.RowStream

/-!
# Chronological replay in models of a fragment

A state records the ordinary proof printed so far, containing a lift for
each processed source line, together with its reusable major implications.
Only pairs of sides that occur as lines of the whole source need a cache.
The output may start with an arbitrary certificate proof. Every bound is
on an actual word scale in the given ordered semiring.
-/
namespace SIT.FragModal
open Semantics RingOps

theorem power_mul_dist {D : Type} {M : Str D} (R : RingOps M) (u v : D) (n : Nat) :
    power R (R.mulFn u v) n = R.mulFn (power R u n) (power R v n) := by
  induction n with
  | zero => exact (R.mul_one _).symm
  | succ n ih =>
    rw [power,ih,power,power,R.mul_assoc,← R.mul_assoc _ u,
      R.mul_comm _ u,R.mul_assoc u,R.mul_assoc]

theorem power_one {D : Type} {M : Str D} (R : RingOps M) (n : Nat) :
    power R (R.emb 1) n = R.emb 1 := by
  rw [power_emb,Nat.one_pow]

namespace Replay
variable {T : Theory} {m : Model T} (h : T.Positive)
local infixr:70 " ⋄ " => FragWord.Word.cat (m.weak h)

def Pref (r p : m.R.Word) := ∃ z, p = r ⋄ z

variable {h} {p r s q a : m.R.Word}

theorem Pref.refl (p : m.R.Word) : Pref h p p :=
  ⟨_,((m.stream h).rightId _).symm⟩

theorem Pref.le (e : Pref h r p) : m.M.le r.scale p.scale := by
  obtain ⟨z,rfl⟩ := e
  exact m.R.le_mul_of_pos_right _ ((m.R.pos_iff _).mpr z.scale_ne)

theorem Pref.extend (e : Pref h r p) (z : m.R.Word) : Pref h r (p ⋄ z) := by
  obtain ⟨v,rfl⟩ := e
  exact ⟨_,(m.stream h).assoc _ _ _⟩

theorem Pref.trans (e : Pref h r p) (e' : Pref h p q) : Pref h r q := by
  obtain ⟨v,rfl⟩ := e'
  exact e.extend v

theorem Pref.member (e : Pref h r p) (ha : (m.stream h).member r a) :
    (m.stream h).member p a := by
  obtain ⟨_,rfl⟩ := e
  exact (m.stream h).member_left ha

theorem push_pref (r a : m.R.Word) : Pref h r ((m.stream h).push r a) :=
  ((Pref.refl r).extend a).extend _

variable (h)

def arrow (L : Lines.Labels m.R.Word) (a b : m.R.Word) := L.impTag ⋄ a ⋄ b

def Covers (L : Lines.Labels m.R.Word) (f : m.R.Word → m.R.Word)
    (p r q : m.R.Word) :=
  let S := m.stream h
  (∀ a, S.member r a → S.member q (f a)) ∧
  (∀ a, S.member p a → ∀ b, S.member p b →
    S.member r (arrow h L a b) → S.member q (arrow h L (f a) (f b)))

abbrev Good (L : Lines.Labels m.R.Word) (q : m.R.Word) :=
  (m.stream h).good ((m.stream h).ok L) q

def limit (C : Nat) (s r : m.R.Word) := m.R.mulFn s.scale (power m.R r.scale C)

def State (L : Lines.Labels m.R.Word) (f : m.R.Word → m.R.Word)
    (C : Nat) (p s r q : m.R.Word) :=
  Pref h s q ∧ Good h L q ∧ Covers h L f p r q ∧ m.M.le q.scale (limit C s r)

/-- Progress is existential. The two witnesses are a complete prefix
of the requested target r and the proof covering that prefix. A finished
state serves at every larger index, so ordinary successor induction works. -/
def Stage (L : Lines.Labels m.R.Word) (f : m.R.Word → m.R.Word)
    (C : Nat) (p s r : m.R.Word) (i : m.D) :=
  ∃ w : m.R.Word, m.M.le w.scale r.scale ∧ Pref h w r ∧ (m.stream h).breakAt w ∧
    (w = r ∨ m.M.le i w.scale) ∧
    ∃ q : m.R.Word, m.M.le q.scale (limit C s r) ∧ State h L f C p s w q

/-- One instance of induction for the supplied semantic predicate. -/
def Induct (m : Model T) (P : m.D → Prop) :=
  (∀ d, m.M.zero d → P d) →
  (∀ d e, m.M.succ d e → P d → P e) →
  ∀ d, P d

/-- To use this instance it suffices to give a single allowed matrix
and prove that it defines the stage on the specified assignment. -/
theorem induct_of_formula {P : m.D → Prop} (σ : Val m.D) (a : Fm)
    (ha : T.allowed a = true) (hw : a.WF) (hf : 1 ∉ a.vars)
    (defP : ∀ d, m.M.sat (set σ 0 d) a ↔ P d) : Induct m P := by
  have erase (i j : m.D) :
      m.M.sat (set (set σ 1 i) 0 j) a ↔ m.M.sat (set σ 0 j) a := by
    apply m.M.sat_free
    intro k hk
    have ne : k ≠ 1 := fun e => hk (e.symm ▸ Form.fresh_of_not_mem_vars hf)
    simp [Semantics.set,ne]
  have ax := m.hi a ha hw hf σ
  simp only [Form.inductionAx, Form.eq, Str.sat, Str.sat_conj, Str.atomic, set_self,
    set_other (by decide : 1 ≠ 0), erase, defP] at ax
  intro start step d
  exact ax ⟨start, fun i hi j hij => step i j hij (hi i rfl)⟩ d

end Replay
end SIT.FragModal
