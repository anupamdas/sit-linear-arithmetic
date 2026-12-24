import SIT.FragCompileTerm

/-!
# Compilation of bounded formulas with exact two-sided ranks

An ordinary bound is computed into one fresh variable. A sharp
bound evaluates the argument of length, then uses the special
length guard. An existential is compiled by duality.
-/
namespace SIT.FragPresentation
open FragBuss FragRank Semantics Form
variable {old : Bool} {D : Type} {R : Ops D} {L : Fm} {k : Nat} {r s : Ranks}
  {ρ : Nat → Nat} {P Q : Val D → Prop}

theorem Real.neg (h : Real old R L r P) : Real old R L r.flip (fun σ => ¬P σ) := by
  obtain ⟨a,ha,wa,na,pa,ea⟩ := h
  exact ⟨.neg a,by simp [rank,ha],wa,na,pa,by simp [Str.sat,ea]⟩

theorem Real.imp (h : Real old R L r P) (g : Real old R L s Q) :
    Real old R L (r.arrow s) (fun σ => P σ → Q σ) := by
  obtain ⟨a,ha,wa,na,pa,ea⟩ := h
  obtain ⟨b,hb,wb,nb,pb,eb⟩ := g
  exact ⟨.imp a b,by simp [rank,ha,hb,rank.returnArrow],⟨wa,wb⟩,
    by simp [vars,na,nb],fun e => by simp [oldGuards,pa e,pb e],by simp [Str.sat,ea,eb]⟩

theorem Real.iff (h : Real old R L r P) (g : Real old R L s Q) :
    Real old R L (r.equiv s) (fun σ => P σ ↔ Q σ) := by
  obtain ⟨a,ha,wa,na,pa,ea⟩ := h
  obtain ⟨b,hb,wb,nb,pb,eb⟩ := g
  exact ⟨.iff a b,by simp [rank,ha,hb,rank.returnIff],⟨wa,wb⟩,
    by simp [vars,na,nb],fun e => by simp [oldGuards,pa e,pb e],by simp [Str.sat,ea,eb]⟩

def Compiles (old : Bool) (R : Ops D) (L : Fm) (r : Ranks) (P : Val D → Prop) :=
  ∀ ⦃k : Nat⦄ ⦃ρ : Nat → Nat⦄, Below k ρ → Real old R L r (fun σ => P (σ ∘ ρ))

private theorem pairTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

variable (cl : Clean L) (hb : Supports old R) (hl : Means R L)
include cl hb hl

theorem comparison (t u : Term) (p : old = true → (t.plain && u.plain) = true)
    (rel : D → D → Prop) (make : Nat → Nat → Atom)
    (ok : ∀ i j, 5 ≤ i → i < j → 1 ∉ (make i j).vars)
    (eq : ∀ σ i j, R.graphs.atomic σ (make i j) ↔ rel (σ i) (σ j)) :
    Compiles old R L .atom (fun σ => rel (R.eval σ t) (R.eval σ u)) := by
  intro k ρ b
  apply term cl hb hl t (fun e => (pairTrue (p e)).1) b (F := fun σ d => rel d (R.eval (σ ∘ ρ) u))
  · intro j e σ d v
    simp only [b.set_eq e]
  intro i ei
  apply term cl hb hl u (fun e => (pairTrue (p e)).2) (b.mono (Nat.le.step ei)) (F := fun σ d => rel (σ i) d)
  · intro j e σ d v
    simp only [set_other (show i ≠ j by omega)]
  intro j ej
  exact ⟨.atom (make i j),rfl,trivial,ok _ _ (Nat.le_trans b.1 ei) ej,fun _ => rfl,fun σ => eq σ i j⟩

theorem universal (t : Term) (p : old = true → t.plain = true) (x : Nat) (body : Compiles old R L r P) :
    Compiles old R L (if t.sharp then r else r.univ)
      (fun σ => ∀ d, R.le d (R.eval σ t) → P (set σ x d)) := by
  intro k ρ b
  have hk := b.1
  cases et : t.sharp with
  | false =>
    apply term cl hb hl t p b (F := fun σ v => ∀ d, R.le d v → P (set (σ ∘ ρ) x d))
    · intro j e σ d v
      simp only [b.set_eq e]
    intro i ei
    have e := b.mono (Nat.le.step ei)
    obtain ⟨a,ha,wa,na,pa,ea⟩ := body (e.extend x)
    refine ⟨.bd (i+1) i a, by simp [rank,ha], ⟨by omega,wa⟩,
      by simp [vars,na]; omega, pa, ?_⟩
    intro σ
    simp only [Str.sat,ea,e.updated,set_other (by omega : i ≠ i+1)]
    rfl
  | true =>
    obtain ⟨u,rfl⟩ : ∃ u, t = .len u := by cases t <;> simp_all [Term.sharp]
    apply term cl hb hl u p b
      (F := fun σ v => ∀ d, R.le d (R.len v) → P (set (σ ∘ ρ) x d))
    · intro j e σ d v
      simp only [b.set_eq e]
    intro i ei
    have e := b.mono (Nat.le.step ei)
    obtain ⟨a,ha,wa,na,pa,ea⟩ := body (e.extend x)
    have valid : (Instr.sharp i).Valid (i+1) :=
      ⟨Or.inr (by omega),by simp [Instr.inputs,show active i from Or.inr (by omega)]⟩
    refine ⟨bind L (i+1) (.sharp i) a,(rank_bind valid L a).trans ha,
      ⟨Instr.wf cl.wf _ _,wa⟩,?_,?_,?_⟩
    · simp [bind,vars,na,Instr.avoids cl.avoids valid]
      omega
    · intro z; simp [bind,oldGuards,Instr.guess_guard,Instr.plain,pa z]
    intro σ
    simp only [hb.bind_sat hl valid (fun _ => rfl),Instr.many,ite_true,ea,e.updated,Instr.expr,Ops.eval]

theorem compileFor (a : Formula) (h : a.bounded = true) (p : old = true → a.plain = true) :
    Compiles old R L a.rank (fun σ => R.sat σ a) := by
  induction a with
  | all | ex => contradiction
  | eq t u =>
    exact comparison cl hb hl t u p Eq Atom.eq
      (fun i j hi hj => by simp [Atom.vars]; omega) (fun _ _ _ => Iff.rfl)
  | le t u =>
    exact comparison cl hb hl t u p R.le Atom.le
      (fun i j hi hj => by simp [Atom.vars]; omega) (fun _ _ _ => Iff.rfl)
  | neg a ih => exact fun {_ _} b => (ih h p b).neg
  | imp a b ih jh =>
    rw [Formula.bounded,Bool.and_eq_true] at h
    exact fun {_ _} e => (ih h.1 (fun z => (pairTrue (show (a.plain && b.plain) = true from p z)).1) e).imp
      (jh h.2 (fun z => (pairTrue (show (a.plain && b.plain) = true from p z)).2) e)
  | iff a b ih jh =>
    rw [Formula.bounded,Bool.and_eq_true] at h
    exact fun {_ _} e => (ih h.1 (fun z => (pairTrue (show (a.plain && b.plain) = true from p z)).1) e).iff
      (jh h.2 (fun z => (pairTrue (show (a.plain && b.plain) = true from p z)).2) e)
  | ball x t a ih =>
    rw [Formula.bounded,Bool.and_eq_true] at h
    have e (z : old = true) := pairTrue (show (t.plain && a.plain) = true from p z)
    intro k ρ b
    exact (universal cl hb hl t (fun z => (e z).1) x (ih h.2 (fun z => (e z).2)) b).congr
      (fun _ => by simp only [Ops.sat,R.eval_set _ _ _ _ h.1])
  | bex x t a ih =>
    rw [Formula.bounded,Bool.and_eq_true] at h
    have ok (z : old = true) := pairTrue (show (t.plain && a.plain) = true from p z)
    have body : Compiles old R L a.rank.flip (fun σ => ¬R.sat σ a) :=
      fun {_ _} b => (ih h.2 (fun z => (ok z).2) b).neg
    intro k ρ b
    have u := (universal cl hb hl t (fun z => (ok z).1) x body b).neg
    have e : (Formula.bex x t a).rank =
        (if t.sharp then a.rank.flip else a.rank.flip.univ).flip := by
      rw [Formula.rank]
      split <;> rfl
    rw [e]
    apply u.congr
    intro σ
    simp [Ops.sat,R.eval_set _ _ _ _ h.1]

omit cl hb hl in
theorem compile (cl : Clean L) (hB : R.Basic) (hl : Means R L) (a : Formula) (h : a.bounded = true) :
    Compiles false R L a.rank (fun σ => R.sat σ a) :=
  compileFor cl (.extended hB) hl a h (by simp)

end SIT.FragPresentation
