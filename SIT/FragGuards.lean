import SIT.FragMSPGraph

/-!
# Relational abbreviation for term evaluation and sharp bounds

An instruction is printed as an ordinary guard in a universal
quantifier. The line language and the Hilbert rules are unchanged.
The guard for length uses a fixed graph on variables 2 and 3. The
finite decoder checks the whole guard against the proposed operation.
-/

namespace SIT.FragPresentation
open FragBuss Semantics Form

inductive Instr
  | zero
  | copy (a : Nat)
  | succ (a : Nat)
  | add (a b : Nat)
  | mul (a b : Nat)
  | half (a : Nat)
  | len (a : Nat)
  | sharp (a : Nat)
  | msp (a b : Nat)
  deriving DecidableEq, Repr

def active (x : Nat) := x = 0 ∨ 5 ≤ x
instance (x : Nat) : Decidable (active x) := by unfold active; infer_instance

namespace Instr

def plain : Instr → Bool
  | .msp .. => false
  | _ => true

def inputs : Instr → List Nat
  | .zero => []
  | .copy a | .succ a | .half a | .len a | .sharp a => [a]
  | .add a b | .mul a b | .msp a b => [a,b]

def Valid (x : Nat) (o : Instr) :=
  active x ∧ ∀ y ∈ o.inputs, active y ∧ y ≠ x

instance (x : Nat) (o : Instr) : Decidable (Valid x o) := by unfold Valid; infer_instance

def expr (ρ : Nat → Term) : Instr → Term
  | .zero => .zero
  | .copy a => ρ a
  | .succ a => .succ (ρ a)
  | .add a b => .add (ρ a) (ρ b)
  | .mul a b => .mul (ρ a) (ρ b)
  | .msp a b => .msp (ρ a) (ρ b)
  | .half a => .half (ρ a)
  | .len a | .sharp a => .len (ρ a)

def many : Instr → Bool
  | .sharp _ => true
  | _ => false

def sizeGraph (L : Fm) (a x : Nat) : Fm :=
  all 2 (imp (Form.eq 2 a) (all 3 (imp (Form.eq 3 x) L)))

def guard (L : Fm) (x : Nat) : Instr → Fm
  | .zero => .atom (.zero x)
  | .copy a => Form.eq a x
  | .succ a => .atom (.succ a x)
  | .add a b => .atom (.add a b x)
  | .mul a b => .atom (.mul a b x)
  | .msp a b => MSP.graph L a b x
  | .half a => all 4 (imp (.atom (.add x x 4)) (imp (neg (Form.eq 4 a)) (.atom (.succ 4 a))))
  | .len a => sizeGraph L a x
  | .sharp a => all 4 (imp (sizeGraph L a 4) (.atom (.le x 4)))

def guess : Fm → Instr
  | .atom (.eq a _) => .copy a
  | .atom (.succ a _) => .succ a
  | .atom (.add a b _) => .add a b
  | .atom (.mul a b _) => .mul a b
  | .all 3 (.imp (.atom (.eq _ b)) (.all 2 (.imp (.atom (.eq _ a))
      (.all 4 (.imp (.atom (.eq ..)) _))))) => .msp a b
  | .all 4 (.imp (.atom (.add ..)) (.imp (.neg (.atom (.eq _ a))) _)) => .half a
  | .all 2 (.imp (.atom (.eq _ a)) _) => .len a
  | .all 4 (.imp (.all 2 (.imp (.atom (.eq _ a)) _)) _) => .sharp a
  | _ => .zero

theorem guess_guard (L : Fm) (x : Nat) (o : Instr) :
    guess (guard L x o) = o := by cases o <;> rfl

def read (L : Fm) (x : Nat) (g : Fm) : Option Instr :=
  let o := guess g
  if o.Valid x ∧ g = o.guard L x then some o else none

theorem read_iff {L g : Fm} {x : Nat} {o : Instr} :
    read L x g = some o ↔ o.Valid x ∧ g = o.guard L x := by
  constructor
  · simp only [read]
    split
    · intro h
      cases Option.some.inj h
      assumption
    · simp
  · rintro ⟨h,rfl⟩
    simp [read,guess_guard,h]

variable {D : Type} {R : Ops D} {x : Nat} {o : Instr} {L : Fm}

theorem wf (h : L.WF) (x : Nat) (o : Instr) : (o.guard L x).WF := by
  cases o <;> simp [guard,sizeGraph,MSP.graph,Form.eq,WF,h,MSP.wf h]

theorem avoids (hl : 1 ∉ L.vars) (h : o.Valid x) : 1 ∉ (o.guard L x).vars := by
  cases o <;> simp [Valid,active,inputs] at h <;>
    simp [guard,sizeGraph,MSP.graph,Form.eq,vars,Atom.vars,hl,MSP.avoids hl] <;> omega

theorem size_sat (hl : ∀ σ, R.graphs.sat σ L ↔ R.len (σ 2) = σ 3)
    (σ : Val D) {a y : Nat} (ha : a ≠ 2) (hy : y ≠ 2) (hy' : y ≠ 3) :
    R.graphs.sat σ (sizeGraph L a y) ↔ R.len (σ a) = σ y := by
  simp only [sizeGraph,Str.sat,Form.eq,Str.atomic,hl,set_self,set_other ha,
    set_other hy',set_other hy,set_other (by decide : 2 ≠ 3)]
  exact ⟨fun h => h _ rfl _ rfl,by rintro h _ rfl _ rfl; exact h⟩

theorem guard_sat_core
    (halfLaw : ∀ x y, x = R.half y ↔ R.add x x = y ∨ R.succ (R.add x x) = y)
    (hb : o.plain = false → R.Basic) (hl : ∀ σ, R.graphs.sat σ L ↔ R.len (σ 2) = σ 3)
    (h : o.Valid x) (σ : Val D) (d : D) :
    R.graphs.sat (set σ x d) (o.guard L x) ↔
      if o.many then R.le d (R.eval σ (o.expr .var)) else d = R.eval σ (o.expr .var) := by
  cases o <;> simp only [Valid, inputs,List.mem_singleton,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq_or_imp,forall_eq] at h
  case len a =>
    rw [guard,size_sat hl _ (by unfold active at *; omega) (by unfold active at *; omega)
      (by unfold active at *; omega),set_self,set_other h.2.2]
    exact eq_comm
  case sharp a =>
    have a4 : a ≠ 4 := by unfold active at *; omega
    have x4 : x ≠ 4 := by unfold active at *; omega
    have a2 : a ≠ 2 := by unfold active at *; omega
    simp only [guard, Str.sat, size_sat hl _ a2 (by decide : 4 ≠ 2) (by decide : 4 ≠ 3),
      Str.atomic,set_self,set_other a4,set_other x4,set_other h.2.2,
      many,expr,Ops.eval,ite_true]
    exact ⟨fun g => g _ rfl,by rintro g _ rfl; exact g⟩
  case msp a b =>
    obtain ⟨hx,⟨ha,ne⟩,hb',ne'⟩ := h
    unfold active at hx ha hb'
    rw [guard,MSP.sat_graph (hb rfl) hl (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),set_self,set_other ne,set_other ne']
    exact eq_comm
  case half a =>
    have a4 : a ≠ 4 := by unfold active at *; omega
    have x4 : x ≠ 4 := by unfold active at *; omega
    simp only [guard,Form.eq,Str.sat,Str.atomic,Functional.Ops.graphs,set_self,set_other a4,
      set_other x4,set_other h.2.2,many,expr,Ops.eval,Bool.false_eq_true,ite_false,halfLaw]
    exact ⟨fun g => Classical.or_iff_not_imp_left.mpr (g _ rfl),by
      rintro g _ rfl ne; exact g.resolve_left ne⟩
  all_goals
    clear halfLaw hb
    simp_all [guard,Form.eq,Str.sat,Str.atomic,Functional.Ops.graphs,many,expr,Ops.eval,eq_comm]

theorem guard_sat (hb : R.Basic) (hl : ∀ σ, R.graphs.sat σ L ↔ R.len (σ 2) = σ 3)
    (h : o.Valid x) (σ : Val D) (d : D) :
    R.graphs.sat (set σ x d) (o.guard L x) ↔
      if o.many then R.le d (R.eval σ (o.expr .var)) else d = R.eval σ (o.expr .var) := by
  exact guard_sat_core hb.half_iff (fun _ => hb) hl h σ d
end Instr
end SIT.FragPresentation
