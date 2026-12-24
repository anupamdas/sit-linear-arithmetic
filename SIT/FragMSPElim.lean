import SIT.FragMSPTerm

/-!
# Polarity-sensitive MSP elimination

A proof of Σᵇ₁ graph definability alone would not justify substituting a
graph under arbitrary negations. We compile each polarity separately.
Sharp binders stay sharp, including when their bounds contain MSP.
Ordinary universal blocks spend the rank increment already present in
the rank of the input. All target levels are positive.
-/
namespace SIT.FragBuss.Elim
open Semantics FragRank
variable {P Q : Pred} {i j : Nat} {r s : Ranks}

def Both (r : Ranks) (P : Pred) :=
  (∀ i, 1 ≤ i → r.pos ≤ i → Compiles i P) ∧
  (∀ i, 1 ≤ i → r.neg ≤ i → Compiles i (fun m σ => ¬ P m σ))

theorem Both.congr (h : Both r P) (e : ∀ m σ, P m σ ↔ Q m σ) : Both r Q :=
  (funext fun m => funext fun σ => propext (e m σ) : P = Q) ▸ h

theorem Both.neg (h : Both r P) : Both r.flip (fun m σ => ¬P m σ) :=
  ⟨h.2,fun i hi e {_ _} b => (h.1 i hi e b).congr (fun _ _ => Classical.not_not.symm)⟩

theorem Both.imp (h : Both r P) (g : Both s Q) : Both (r.arrow s)
    (fun m σ => P m σ → Q m σ) := by
  constructor
  · intro i hi e k ρ b
    obtain ⟨u,v⟩ := Nat.max_le.mp (show max r.neg s.pos ≤ i from e)
    exact ((h.2 i hi u b).or (g.1 i hi v b)).congr (fun _ _ => by simp [Classical.or_iff_not_imp_left])
  · intro i hi e k ρ b
    obtain ⟨u,v⟩ := Nat.max_le.mp (show max r.pos s.neg ≤ i from e)
    exact ((h.1 i hi u b).and (g.2 i hi v b)).congr (fun _ _ => Classical.not_imp.symm)

theorem Both.and (h : Both r P) (g : Both s Q) : Both (r.join s)
    (fun m σ => P m σ ∧ Q m σ) := by
  have e : (r.arrow s.flip).flip = r.join s := rfl
  rw [← e]
  exact (h.imp g.neg).neg.congr (fun _ _ => by simp [Classical.not_imp])

theorem Both.iff (h : Both r P) (g : Both s Q) : Both (r.equiv s)
    (fun m σ => P m σ ↔ Q m σ) :=
  ((h.imp g).and (g.imp h)).congr (fun _ _ => ⟨fun a => ⟨a.1,a.2⟩,fun a => ⟨a.mp,a.mpr⟩⟩)

def existsB (t : Term) (x : Nat) (P : Pred) : Pred :=
  fun m σ => ∃ v, m.R.le v (m.R.eval σ t) ∧ P m (set σ x v)

theorem Both.ordinary (h : Both r P) (t : Term) (x : Nat) :
    Both r.someQ (existsB t x P) := by
  constructor
  · intro i hi e k ρ b
    have le := (Nat.max_le.mp (show max 1 r.pos ≤ i from e)).2
    apply term hi t b (F := fun m σ u => ∃ v, m.R.le v u ∧ P m (set (σ ∘ ρ) x v))
    · intro j l m σ d v; simp only [b.set_eq l]
    intro j l
    have a := b.mono (Nat.le.step l)
    exact (Rep.ex hi (t := .var j) rfl (k := j+1) (by simp [Term.omits])
      (h.1 i hi le (a.extend x))).congr (fun m σ => by simp only [a.updated,Ops.eval])
  · intro i hi e k ρ b
    change max 1 r.pos + 1 ≤ i at e
    apply term hi t b (F := fun m σ u => ¬∃ v, m.R.le v u ∧ P m (set (σ ∘ ρ) x v))
    · intro j l m σ d v; simp only [b.set_eq l]
    intro j l
    have a := b.mono (Nat.le.step l)
    obtain ⟨f,p,test,sat⟩ := h.1 (max 1 r.pos) (Nat.le_max_left ..) (Nat.le_max_right ..)
      (a.extend x)
    obtain ⟨bf,rf⟩ := Formula.test_iff.mp test
    refine ⟨.neg (.bex (j+1) (.var j) f),by simp [Formula.plain,Term.plain,p],
      Formula.test_iff.mpr ⟨by simp [Formula.bounded,Term.omits,bf],?_⟩,?_⟩
    · change max 1 f.rank.pos + 1 ≤ i
      omega
    · intro m σ
      simp only [Ops.sat,Ops.eval,sat,a.updated,set_other (by omega : j ≠ j+1)]

theorem Both.sharp (h : Both r P) (t : Term) (x : Nat) :
    Both r (existsB (.len t) x P) := by
  constructor
  · intro i hi e k ρ b
    apply term hi t b (F := fun m σ u => ∃ v, m.R.le v (m.R.len u) ∧ P m (set (σ ∘ ρ) x v))
    · intro j l m σ d v; simp only [b.set_eq l]
    intro j l
    have a := b.mono (Nat.le.step l)
    exact (Rep.ex hi (t := .len (.var j)) rfl (k := j+1) (by simp [Term.omits])
      (h.1 i hi e (a.extend x))).congr (fun m σ => by simp only [a.updated,Ops.eval])
  · intro i hi e k ρ b
    apply term hi t b (F := fun m σ u => ¬∃ v, m.R.le v (m.R.len u) ∧ P m (set (σ ∘ ρ) x v))
    · intro j l m σ d v; simp only [b.set_eq l]
    intro j l
    have a := b.mono (Nat.le.step l)
    obtain ⟨f,p,test,sat⟩ := h.2 i hi e (a.extend x)
    refine ⟨.ball (j+1) (.len (.var j)) f,by simp [Formula.plain,Term.plain,p],
      (Formula.sharp_all (by simp [Term.omits])).trans test,?_⟩
    intro m σ
    simp [Ops.sat,Ops.eval,sat,a.updated,Semantics.set]

theorem Both.bex (h : Both r P) (t : Term) (x : Nat) :
    Both (if t.sharp then r else r.someQ) (existsB t x P) := by
  cases e : t.sharp with
  | false => exact h.ordinary t x
  | true =>
    obtain ⟨u,rfl⟩ : ∃ u, t = .len u := by cases t <;> simp_all [Term.sharp]
    exact h.sharp u x

theorem compile (a : Formula) (ha : a.bounded = true) :
    Both a.rank (fun m σ => m.R.sat σ a) := by
  induction a with
  | all | ex => contradiction
  | eq t u =>
    constructor <;> intro i hi _
    · exact comparison hi t u (fun _ => Eq) fun x y =>
        ⟨.eq (.var x) (.var y),rfl,Formula.test_iff.mpr ⟨rfl,Nat.zero_le _⟩,fun _ _ => Iff.rfl⟩
    · exact comparison hi t u (fun _ a b => a ≠ b) fun x y =>
        ⟨.neg (.eq (.var x) (.var y)),rfl,Formula.test_iff.mpr ⟨rfl,Nat.zero_le _⟩,fun _ _ => Iff.rfl⟩
  | le t u =>
    constructor <;> intro i hi _
    · exact comparison hi t u (fun m => m.R.le) fun x y =>
        ⟨.le (.var x) (.var y),rfl,Formula.test_iff.mpr ⟨rfl,Nat.zero_le _⟩,fun _ _ => Iff.rfl⟩
    · exact comparison hi t u (fun m a b => ¬ m.R.le a b) fun x y =>
        ⟨.neg (.le (.var x) (.var y)),rfl,Formula.test_iff.mpr ⟨rfl,Nat.zero_le _⟩,fun _ _ => Iff.rfl⟩
  | neg _ ih => exact (ih ha).neg
  | imp _ _ ih jh =>
    rw [Formula.bounded,Bool.and_eq_true] at ha
    exact (ih ha.1).imp (jh ha.2)
  | iff _ _ ih jh =>
    rw [Formula.bounded,Bool.and_eq_true] at ha
    exact (ih ha.1).iff (jh ha.2)
  | bex x t a ih =>
    rw [Formula.bounded,Bool.and_eq_true] at ha
    exact ((ih ha.2).bex t x).congr (fun m σ => by
      simp only [existsB,Ops.sat,m.R.eval_set _ _ _ _ ha.1])
  | ball x t a ih =>
    rw [Formula.bounded,Bool.and_eq_true] at ha
    have e : (Formula.ball x t a).rank =
        (if t.sharp then a.rank.flip else a.rank.flip.someQ).flip := by
      rw [Formula.rank]
      split <;> rfl
    rw [e]
    exact ((ih ha.2).neg.bex t x).neg.congr (fun m σ => by
      simp [existsB,Ops.sat,m.R.eval_set _ _ _ _ ha.1])

end SIT.FragBuss.Elim
