import SIT.FragUCompileTerm

/-!
# Compilation of bounded formulas with exact two-sided ranks

An ordinary bound is computed into one fresh variable. A sharp
bound evaluates the argument of length, then uses the special
length guard. An existential is compiled by duality.
-/
namespace SIT.FragU.Compiler
open FragTable FragPresentation FragBuss FragRank Semantics Form
variable {L : Fm} {k : Nat} {r s : Ranks}
  {ρ : Nat → Nat} {P Q : ∀ m : Model, Val m.D → Prop}

theorem Real.neg (h : Real L r P) : Real L r.flip (fun m σ => ¬P m σ) := by
  obtain ⟨a,ha,wa,na,ea⟩ := h
  exact ⟨.neg a,by simp [rank,ha],wa,na,by simp [Str.sat,ea]⟩

theorem Real.imp (h : Real L r P) (g : Real L s Q) :
    Real L (r.arrow s) (fun m σ => P m σ → Q m σ) := by
  obtain ⟨a,ha,wa,na,ea⟩ := h
  obtain ⟨b,hb,wb,nb,eb⟩ := g
  exact ⟨.imp a b,by simp [rank,ha,hb,rank.returnArrow],⟨wa,wb⟩,
    by simp [vars,na,nb],by simp [Str.sat,ea,eb]⟩

theorem Real.iff (h : Real L r P) (g : Real L s Q) :
    Real L (r.equiv s) (fun m σ => P m σ ↔ Q m σ) := by
  obtain ⟨a,ha,wa,na,ea⟩ := h
  obtain ⟨b,hb,wb,nb,eb⟩ := g
  exact ⟨.iff a b,by simp [rank,ha,hb,rank.returnIff],⟨wa,wb⟩,
    by simp [vars,na,nb],by simp [Str.sat,ea,eb]⟩

def Compiles (L : Fm) (r : Ranks) (P : ∀ m : Model, Val m.D → Prop) :=
  ∀ ⦃k : Nat⦄ ⦃ρ : Nat → Nat⦄, Below k ρ → Real L r (fun m σ => P m (σ ∘ ρ))

variable (cl : Clean L) (hl : ∀ m : Model, Means m.O L)
include cl hl

theorem comparison (t u : Term) (rel : ∀ m : Model, m.D → m.D → Prop) (make : Nat → Nat → Atom)
    (ok : ∀ i j, 5 ≤ i → i < j → 1 ∉ (make i j).vars)
    (eq : ∀ m : Model, ∀ σ i j, m.M.atomic σ (make i j) ↔ rel m (σ i) (σ j)) :
    Compiles L .atom (fun m σ => rel m (m.O.eval σ t) (m.O.eval σ u)) := by
  intro k ρ b
  apply term cl hl t b (F := fun m σ d => rel m d (m.O.eval (σ ∘ ρ) u))
  · intro j e m σ d v
    simp only [b.set_eq e]
  intro i ei
  apply term cl hl u (b.mono (Nat.le.step ei)) (F := fun m σ d => rel m (σ i) d)
  · intro j e m σ d v
    simp only [set_other (show i ≠ j by omega)]
  intro j ej
  exact ⟨.atom (make i j),rfl,trivial,ok _ _ (Nat.le_trans b.1 ei) ej,fun m σ => eq m σ i j⟩

theorem universal (t : Term) (x : Nat) (body : Compiles L r P) :
    Compiles L (if t.sharp then r else r.univ)
      (fun m σ => ∀ d, m.O.le d (m.O.eval σ t) → P m (set σ x d)) := by
  intro k ρ b
  have hk := b.1
  cases et : t.sharp with
  | false =>
    apply term cl hl t b (F := fun m σ v => ∀ d, m.O.le d v → P m (set (σ ∘ ρ) x d))
    · intro j e m σ d v
      simp only [b.set_eq e]
    intro i ei
    have e := b.mono (Nat.le.step ei)
    obtain ⟨a,ha,wa,na,ea⟩ := body (e.extend x)
    refine ⟨.bd (i+1) i a, by simp [rank,ha], ⟨by omega,wa⟩,
      by simp [vars,na]; omega, ?_⟩
    intro m σ
    simp only [Str.sat,ea,e.updated,set_other (by omega : i ≠ i+1)]
    rfl
  | true =>
    obtain ⟨u,rfl⟩ : ∃ u, t = .len u := by cases t <;> simp_all [Term.sharp]
    apply term cl hl u b
      (F := fun m σ v => ∀ d, m.O.le d (m.O.len v) → P m (set (σ ∘ ρ) x d))
    · intro j e m σ d v
      simp only [b.set_eq e]
    intro i ei
    have e := b.mono (Nat.le.step ei)
    obtain ⟨a,ha,wa,na,ea⟩ := body (e.extend x)
    have valid : (Instr.sharp i).Valid (i+1) :=
      ⟨Or.inr (by omega),by simp [Instr.inputs,show active i from Or.inr (by omega)]⟩
    refine ⟨bind L (i+1) (.sharp i) a,(rank_bind valid L a).trans ha,
      ⟨Instr.wf cl.wf _ _,wa⟩,?_,?_⟩
    · simp [FragPresentation.bind,vars,na,Instr.avoids cl.avoids valid]
      omega
    intro m σ
    change m.O.graphs.sat σ (bind _ _ _ _) ↔ _
    simp only [sat_bind m.h.toBasic (hl m) valid,Instr.many,ite_true,ea,e.updated,Instr.expr,Ops.eval]

theorem compile (a : Formula) (h : a.bounded = true) :
    Compiles L a.rank (fun m σ => m.O.sat σ a) := by
  induction a with
  | all | ex => contradiction
  | eq t u =>
    exact comparison cl hl t u (fun _ => Eq) Atom.eq
      (fun i j hi hj => by simp [Atom.vars]; omega) (fun _ _ _ _ => Iff.rfl)
  | le t u =>
    exact comparison cl hl t u (fun m => m.O.le) Atom.le
      (fun i j hi hj => by simp [Atom.vars]; omega) (fun _ _ _ _ => Iff.rfl)
  | neg a ih => exact fun {_ _} b => (ih h b).neg
  | imp a b ih jh =>
    rw [Formula.bounded,Bool.and_eq_true] at h
    exact fun {_ _} e => (ih h.1 e).imp (jh h.2 e)
  | iff a b ih jh =>
    rw [Formula.bounded,Bool.and_eq_true] at h
    exact fun {_ _} e => (ih h.1 e).iff (jh h.2 e)
  | ball x t a ih =>
    rw [Formula.bounded,Bool.and_eq_true] at h
    intro k ρ b
    exact (universal cl hl t x (ih h.2) b).congr
      (fun m _ => by simp only [Ops.sat,m.O.eval_set _ _ _ _ h.1])
  | bex x t a ih =>
    rw [Formula.bounded,Bool.and_eq_true] at h
    have body : Compiles L a.rank.flip (fun m σ => ¬m.O.sat σ a) := fun {_ _} b => (ih h.2 b).neg
    intro k ρ b
    have u := (universal cl hl t x body b).neg
    have e : (Formula.bex x t a).rank =
        (if t.sharp then a.rank.flip else a.rank.flip.univ).flip := by
      rw [Formula.rank]
      split <;> rfl
    rw [e]
    apply u.congr
    intro m σ
    simp [Ops.sat,m.O.eval_set _ _ _ _ h.1]

end SIT.FragU.Compiler
