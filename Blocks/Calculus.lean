import SIT.FragPositive
import SIT.FragCalcGuards

/-!
# The common substitution-free calculus

The new scheme is polynomial induction. All logic and all fixed arithmetic
axioms are those of the existing MSP presentation. No auxiliary rule or
additional axiom scheme is used. The other branch is definitionally the
old successor-induction calculus at the indicated level.
-/

namespace Blocks

open SIT SIT.Form SIT.FragPresentation SIT.FragLengthGraph SIT.Replay
abbrev noInd : Fm → Bool := fun _ => false
abbrev base := extension lengthF
abbrev sharp := admits lengthF 0

/-- Literal half test for the two bound variables of the PIND step.
The activity restriction applies inside matrices. The outer induction
diagram itself has the two reserved positions 0 and 1. -/
def halfTest : Fm := Instr.guard lengthF 0 (.half 1)

def pind (f : Fm) : Fm :=
  imp (conj (all 0 (imp (.atom (.zero 0)) f))
    (all 1 (imp (all 0 (imp halfTest f)) (all 0 (imp (Form.eq 0 1) f)))))
      (all 0 f)

def PindAx (a : Fm) := ∃ f, sharp f = true ∧ f.WF ∧ 1 ∉ f.vars ∧ a = pind f

theorem pind_wf {a : Fm} (h : a.WF) : (pind a).WF := by
  simp only [pind, halfTest, Instr.guard, Form.eq, conj, WF, h, and_self]

theorem PindAx.wf {a : Fm} (h : PindAx a) : a.WF := by
  obtain ⟨_,_,hw,_,rfl⟩ := h
  exact pind_wf hw

def SAx (a : Fm) := FragCalc.Ax noInd base Empty a ∨ PindAx a

def S : Calculus Fm Nat := ⟨SAx,imp,all,fun h => Form.imp.inj h⟩
abbrev T (i : Nat) := FragCalc.H (admits lengthF i) base Empty

def Proves (C : Calculus Fm Nat) (A : Fm) :=
  ∃ p, Derivation C [] (p ++ [A])

theorem T_same (i : Nat) (A : Fm) :
    Proves (T i) A ↔ (FragPositive.T i).Proves A := Iff.rfl

variable {a : Fm} {b : List Fm}

/-- A fixed finite set of PIND instances can be put on the old calculus's
finite base list with the successor scheme disabled. -/
def Only (b : List Fm) := ∀ a ∈ b, PindAx a

theorem Only.append {u v : List Fm} (hu : Only u) (hv : Only v) : Only (u ++ v) :=
  fun a h => (List.mem_append.mp h).elim (hu a) (hv a)

theorem Only.base_wf (h : Only b) : ∀ a ∈ b ++ base, a.WF := by
  intro a ha
  rcases List.mem_append.mp ha with h' | h'
  · exact (h a h').wf
  · exact extension_wf length_wf _ h'

theorem Only.ax (h : Only b) (ha : FragCalc.Ax noInd (b ++ base) Empty a) :
    SAx a := by
  cases ha with
  | basic a hmem =>
    rw [embed_empty]
    rcases List.mem_append.mp hmem with hv|hv
    · exact .inr (h a hv)
    · exact .inl (by simpa only [embed_empty] using
        (FragCalc.Ax.basic (admitInd := noInd) (P := Empty) _ hv))
  | ind _ ha => contradiction
  | k => exact .inl (.k _ _)
  | s => exact .inl (.s _ _ _)
  | cl => exact .inl (.cl _ _)
  | iL => exact .inl (.iL _ _)
  | iR => exact .inl (.iR _ _)
  | iI => exact .inl (.iI _ _)
  | dist => exact .inl (.dist _ _ _)
  | t => exact .inl (.t _ _)
  | four => exact .inl (.four _ _)
  | comm => exact .inl (.comm _ _ _)
  | five => exact .inl (.five _ _)
  | eqRefl => exact .inl (.eqRefl _)
  | eqSymm => exact .inl (.eqSymm _ _)
  | eqTrans => exact .inl (.eqTrans _ _ _)
  | den _ _ h => exact .inl (.den _ _ h)
  | ax12 => exact .inl (.ax12 _ _ _)
  | congr => exact .inl (.congr _ _ _)
  | holeCong i | holeVac i => cases i
  | atomVac _ _ h => exact .inl (.atomVac _ _ h)
  | bd _ _ _ h => exact .inl (.bd _ _ _ h)

theorem Only.lift (h : Only b) {p Γ : List Fm}
    (hp : Derivation (FragCalc.H noInd (b ++ base) Empty) Γ p) :
    Derivation S Γ p := by
  induction hp with
  | nil => exact .nil
  | snoc _ s ih =>
    apply ih.snoc
    cases s with
    | ax ha => exact .ax (h.ax ha)
    | mp h1 h2 => exact .mp h1 h2
    | gen x h1 => exact .gen x h1

theorem Only.proof (h : Only b) (d : FragCalc.Provable noInd (b ++ base) a) :
    Proves S a := by
  obtain ⟨p,hp⟩ := d
  exact ⟨p,h.lift hp⟩

end Blocks
