import Blocks.Numerical

/-!
# Relational compiler on the common basic class

Port of SIT.SharpCompile with a weaker hypothesis on the worlds.
This uses neither successor induction nor polynomial induction.
Every full model of the finite basis expands to one such world.
-/
namespace Blocks
open SIT SIT.FragBuss SIT.FragPresentation SIT.FragLengthGraph SIT.Semantics

structure World where
  D : Type
  O : Ops D
  h : O.Basic
  hl : Means O lengthF

abbrev World.M (m : World) := m.O.graphs
noncomputable abbrev World.std (m : World) := Ground.canon m.h

def natural : World := ⟨Nat,FragBuss.standard,standard_basic,standard_length⟩

end Blocks

open SIT
namespace Blocks.Compiler
open FragPresentation FragBuss FragRank Semantics Form
variable {L : Fm} {k : Nat} {r : Ranks}
  {ρ : Nat → Nat} {P Q : ∀ m : World, Val m.D → Prop}

def Real (L : Fm) (r : Ranks) (P : ∀ m : World, Val m.D → Prop) :=
  ∃ a : Fm, rank L a = some r ∧ a.WF ∧ 1 ∉ a.vars ∧ ∀ m : World, ∀ σ, m.M.sat σ a ↔ P m σ

theorem Real.congr (h : Real L r P) (e : ∀ m σ, P m σ ↔ Q m σ) : Real L r Q :=
  (funext fun m => funext fun σ => propext (e m σ) : P = Q) ▸ h

def Stable (k : Nat) (F : ∀ m : World, Val m.D → m.D → Prop) :=
  ∀ j, k ≤ j → ∀ m σ d v, F m (set σ j d) v ↔ F m σ v

def Value (L : Fm) (k : Nat) (v : ∀ m : World, Val m.D → m.D) :=
  ∀ ⦃r : Ranks⦄ ⦃F : ∀ m : World, Val m.D → m.D → Prop⦄, Stable k F →
    (∀ j, k ≤ j → Real L r (fun m σ => F m σ (σ j))) →
    Real L r (fun m σ => F m σ (v m σ))

variable (cl : Clean L) (hl : ∀ m : World, Means m.O L)
include cl hl

theorem instruction {o : Instr} (hv : o.Valid k) (hm : o.many = false) :
    Value L k (fun m σ => m.O.eval σ (o.expr .var)) := by
  intro r F sf body
  obtain ⟨a,ha,wa,na,ea⟩ := body k (Nat.le_refl _)
  have ne : k ≠ 1 := by have := hv.1; unfold active at this; omega
  refine ⟨bind L k o a,(rank_bind hv _ _).trans ha,⟨Instr.wf cl.wf k o,wa⟩,?_,?_⟩
  · simp [FragPresentation.bind,vars,ne.symm,na,Instr.avoids cl.avoids hv]
  · intro m σ
    change m.O.graphs.sat σ (bind _ _ _ _) ↔ _
    simp only [sat_bind m.h (hl m) hv,hm,Bool.false_eq_true,ite_false,ea,set_self,sf k (Nat.le_refl _)]

theorem term (t : Term) (b : Below k ρ) :
    Value L k (fun m σ => m.O.eval (σ ∘ ρ) t) := by
  induction t generalizing k with
  | var i =>
    exact instruction cl hl (o := .copy (ρ i))
      ⟨Or.inr b.1, by simp [Instr.inputs,(b.2 i).1,Nat.ne_of_lt (b.2 i).2]⟩ rfl
  | zero =>
    exact instruction cl hl (o := .zero) ⟨Or.inr b.1,by simp [Instr.inputs]⟩ rfl
  | one =>
    intro r F sf body
    have h := instruction cl hl (o := .zero) (k := k)
      ⟨Or.inr b.1,by simp [Instr.inputs]⟩ rfl
    have g := h (r := r) (F := fun m σ d => F m σ (m.O.succ d))
      (fun j e m σ d v => sf j e m σ d (m.O.succ v))
    refine Real.congr (g ?_) ?_
    · intro i ei
      have u := instruction cl hl (o := .succ i) (k := i+1)
        ⟨Or.inr (by have := b.1; omega),by
          simp [Instr.inputs,show active i from Or.inr (Nat.le_trans b.1 ei)]⟩ rfl
      exact u (F := F) (fun j e => sf j (by omega)) (fun j e => body j (by omega))
    · intro m σ; simp [Instr.expr,Ops.eval,m.h.discrete.succ_zero]
  | succ t ih | half t ih | len t ih =>
    intro r F sf body
    first
    | refine ih b (r := r) (F := fun m σ d => F m σ (m.O.succ d))
        (fun j e m σ d v => sf j e m σ d _) ?_
    | refine ih b (r := r) (F := fun m σ d => F m σ (m.O.half d))
        (fun j e m σ d v => sf j e m σ d _) ?_
    | refine ih b (r := r) (F := fun m σ d => F m σ (m.O.len d))
        (fun j e m σ d v => sf j e m σ d _) ?_
    all_goals
      intro i ei
      have hi : active i := Or.inr (Nat.le_trans b.1 ei)
      have next : active (i+1) := Or.inr (by have := b.1; omega)
      have s : Stable (i+1) F := fun j e => sf j (by omega)
      have a := fun j (e : i+1 ≤ j) => body j (by omega)
      first
      | exact instruction cl hl (o := .succ i) ⟨next,by simp [Instr.inputs,hi]⟩ rfl s a
      | exact instruction cl hl (o := .half i) ⟨next,by simp [Instr.inputs,hi]⟩ rfl s a
      | exact instruction cl hl (o := .len i) ⟨next,by simp [Instr.inputs,hi]⟩ rfl s a
  | add t u ih jh | mul t u ih jh | msp t u ih jh =>
    intro r F sf body
    first
    | refine ih b (r := r) (F := fun m σ d => F m σ (m.O.add d (m.O.eval (σ ∘ ρ) u))) ?_ ?_
    | refine ih b (r := r) (F := fun m σ d => F m σ (m.O.mul d (m.O.eval (σ ∘ ρ) u))) ?_ ?_
    | refine ih b (r := r) (F := fun m σ d => F m σ (m.O.msp d (m.O.eval (σ ∘ ρ) u))) ?_ ?_
    · intro j e m σ d v
      simp only [b.set_eq e]
      exact sf j e m σ d _
    · intro i ei
      first
      | refine jh (b.mono (Nat.le.step ei)) (r := r)
          (F := fun m σ d => F m σ (m.O.add (σ i) d)) ?_ ?_
      | refine jh (b.mono (Nat.le.step ei)) (r := r)
          (F := fun m σ d => F m σ (m.O.mul (σ i) d)) ?_ ?_
      | refine jh (b.mono (Nat.le.step ei)) (r := r)
          (F := fun m σ d => F m σ (m.O.msp (σ i) d)) ?_ ?_
      · intro j e m σ d v
        simp only [set_other (show i ≠ j by omega)]
        exact sf j (by omega) m σ d _
      · intro j ej
        have hi : active i := Or.inr (Nat.le_trans b.1 ei)
        have hj : active j := Or.inr (by have := b.1; omega)
        have next : active (j+1) := Or.inr (by have := b.1; omega)
        have s : Stable (j+1) F := fun k e => sf k (by omega)
        have a := fun k (e : j+1 ≤ k) => body k (by omega)
        first
        | exact instruction cl hl (o := .add i j)
            ⟨next,by simp [Instr.inputs,hi,hj]; omega⟩ rfl s a
        | exact instruction cl hl (o := .mul i j)
            ⟨next,by simp [Instr.inputs,hi,hj]; omega⟩ rfl s a
        | exact instruction cl hl (o := .msp i j)
            ⟨next,by simp [Instr.inputs,hi,hj]; omega⟩ rfl s a

end Blocks.Compiler

/-!
# Compilation of bounded formulas with exact two-sided ranks

An ordinary bound is computed into one fresh variable. A sharp
bound evaluates the argument of length, then uses the special
length guard. An existential is compiled by duality.
-/
namespace Blocks.Compiler
open FragPresentation FragBuss FragRank Semantics Form
variable {L : Fm} {k : Nat} {r s : Ranks}
  {ρ : Nat → Nat} {P Q : ∀ m : World, Val m.D → Prop}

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

def Compiles (L : Fm) (r : Ranks) (P : ∀ m : World, Val m.D → Prop) :=
  ∀ ⦃k : Nat⦄ ⦃ρ : Nat → Nat⦄, Below k ρ → Real L r (fun m σ => P m (σ ∘ ρ))

variable (cl : Clean L) (hl : ∀ m : World, Means m.O L)
include cl hl

theorem comparison (t u : Term) (rel : ∀ m : World, m.D → m.D → Prop) (make : Nat → Nat → Atom)
    (ok : ∀ i j, 5 ≤ i → i < j → 1 ∉ (make i j).vars)
    (eq : ∀ m : World, ∀ σ i j, m.M.atomic σ (make i j) ↔ rel m (σ i) (σ j)) :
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
    simp only [sat_bind m.h (hl m) valid,Instr.many,ite_true,ea,e.updated,Instr.expr,Ops.eval]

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

end Blocks.Compiler
