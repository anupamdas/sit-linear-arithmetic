import SIT.AuxWorld

/-!
# Propositional extension of a set of assumptions

The assumptions can be used only by modus ponens. Generalization is
already available inside a closed theorem. Each stage considers the
formula with a particular numerical code, and the union is closed
deductively only after the construction.
-/

namespace SIT.Aux
variable {P : Type}

open Form

inductive Ded (b : List Fm) (Γ : Form P → Prop) : Form P → Prop where
  | thm {a} (h : Provable b a) : Ded b Γ a
  | hyp {a} (h : Γ a) : Ded b Γ a
  | mp {a c} (h : Ded b Γ (imp a c)) (ha : Ded b Γ a) : Ded b Γ c

variable {b : List Fm} {Γ Δ : Form P → Prop} {a c : Form P}

namespace Ded

theorem core (b : List Fm) (Γ : Form P → Prop) : HProp.Core (Ded b Γ) where
  k A B := .thm (.ax (.k A B))
  s A B C := .thm (.ax (.s A B C))
  mp := Ded.mp
  cl A B := .thm (.ax (.cl A B))

theorem weaken (h : Ded b Γ a) (hsub : ∀ z, Γ z → Δ z) : Ded b Δ a := by
  induction h with
  | thm hp => exact .thm hp
  | hyp hz => exact .hyp (hsub _ hz)
  | mp _ _ ih ia => exact .mp ih ia

theorem deduct (h : Ded b (fun z => Γ z ∨ z = a) c) : Ded b Γ (imp a c) := by
  let d := core b Γ
  induction h with
  | thm hp => exact d.weaken (.thm hp) a
  | hyp hz =>
    rcases hz with hz | rfl
    · exact d.weaken (.hyp hz) a
    · exact d.identity _
  | mp _ _ ih ia => exact d.under ih ia

end Ded

variable [Index P]

namespace Linden

/-- Consider at most one new formula at a time. Codes with no formula
    simply leave the current set unchanged. -/
def stage (b : List Fm) (Γ : Form P → Prop) (a : Form P) : Nat → Form P → Prop
  | 0 => Γ
  | n + 1 =>
    let S := stage b Γ a n
    fun z => S z ∨ (code z = n ∧ ¬ Ded b (fun y => S y ∨ y = z) a)

def limit (b : List Fm) (Γ : Form P → Prop) (a : Form P) (z : Form P) : Prop :=
  ∃ n, stage b Γ a n z

theorem mono {m n : Nat} (h : m ≤ n) (z : Form P) :
    stage b Γ a m z → stage b Γ a n z := by
  induction h with
  | refl => exact fun h => h
  | step _ ih => exact fun h => Or.inl (ih h)

theorem avoids (h : ¬ Ded b Γ a) (n : Nat) : ¬ Ded b (stage b Γ a n) a := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro hd
    let S := stage b Γ a n
    let add := fun z => code z = n ∧ ¬ Ded b (fun y => S y ∨ y = z) a
    by_cases he : ∃ z, add z
    · obtain ⟨z, hz, hn⟩ := he
      apply hn
      apply hd.weaken
      intro y hy
      rcases hy with hy | ⟨hcode, _⟩
      · exact Or.inl hy
      · exact Or.inr (code_inj (hcode.trans hz.symm))
    · apply ih
      exact hd.weaken (fun z hz => hz.resolve_right (fun h => he ⟨z, h⟩))

/-- A finite proof uses hypotheses from a single stage. -/
theorem finite (h : Ded b (limit b Γ a) c) : ∃ n, Ded b (stage b Γ a n) c := by
  induction h with
  | thm hp => exact ⟨0, .thm hp⟩
  | hyp hz =>
    obtain ⟨n, hn⟩ := hz
    exact ⟨n, .hyp hn⟩
  | mp _ _ ih ia =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := ia
    exact ⟨max n m, .mp (hn.weaken (mono (Nat.le_max_left n m)))
      (hm.weaken (mono (Nat.le_max_right n m)))⟩

/-- If a formula was omitted, the stage at its code supplies a
    deduction of the forbidden conclusion from that formula. -/
theorem maximal (h : ¬ Ded b (limit b Γ a) c) : Ded b (limit b Γ a) (imp c a) := by
  apply Ded.deduct
  apply Classical.byContradiction
  intro hnot
  apply h
  apply Ded.hyp
  refine ⟨code c + 1, Or.inr ⟨rfl, ?_⟩⟩
  intro hd
  apply hnot
  apply hd.weaken
  intro z hz
  exact Or.imp_left (fun hh => ⟨code c, hh⟩) hz

end Linden

theorem extend (h : ¬ Ded b Γ a) :
    ∃ w : World P b, (∀ z, Γ z → w.holds z) ∧ ¬ w.holds a := by
  let S := Linden.limit b Γ a
  let d := Ded.core b S
  have hmiss : ¬ Ded b S a := by
    intro hp
    obtain ⟨n, hn⟩ := Linden.finite hp
    exact Linden.avoids h n hn
  have na : Ded b S a.neg := by
    apply Classical.byContradiction
    intro hn
    exact hmiss (.mp (d.clavius a) (Linden.maximal hn))
  have opposite : ∀ z, ¬ Ded b S z → Ded b S z.neg := by
    intro z hz
    exact .mp (.mp (d.cp z a) (Linden.maximal hz)) na
  have himp : ∀ x y, Ded b S (imp x y) ↔ (Ded b S x → Ded b S y) := by
    intro x y
    constructor
    · exact fun p q => .mp p q
    · intro f
      by_cases hx : Ded b S x
      · exact d.weaken (f hx) x
      · exact .mp (d.absurd x y) (opposite x hx)
  have hneg : ∀ z, Ded b S (neg z) ↔ ¬ Ded b S z := by
    intro z
    exact ⟨fun hn hz => hmiss (.mp (.mp (d.absurd z a) hn) hz), opposite z⟩
  let w : World P b := ⟨Ded b S, fun hp => .thm hp, himp, hneg⟩
  exact ⟨w, fun z hz => Ded.hyp ⟨0, hz⟩, hmiss⟩

end SIT.Aux
