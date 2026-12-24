import Blocks.Segment

/-!
# Interpreting arbitrary formulas on the first stabilized logarithm

The bound of a bounded universal stays unchanged since the substructure
is initial. All other quantifiers acquire precisely the membership guard.
-/
namespace Blocks.Cut
open SIT SIT.Semantics SIT.FragBuss SIT.FragPresentation SIT.FragLengthGraph SIT.Form

def rel : Fm → Fm
  | .atom a => .atom a
  | .hole i _ => nomatch i
  | .imp a b => imp (rel a) (rel b)
  | .neg a => neg (rel a)
  | .iff a b => iff (rel a) (rel b)
  | .all i a => all i (imp (member i) (rel a))
  | .bd i j a => bd i j (rel a)

theorem rel_wf (a : Fm) (h : a.WF) : (rel a).WF := by
  induction a with
  | hole i => cases i
  | atom => trivial
  | neg a t => exact t h
  | imp a b t u | iff a b t u => exact ⟨t h.1,u h.2⟩
  | all i a t => exact ⟨member_wf i,t h⟩
  | bd i j a t => exact ⟨h.1,t h.2⟩

theorem rel_fresh (a : Fm) {k : Nat} (h : a.Fresh k) : (rel a).Fresh k := by
  induction a with
  | hole i => cases i
  | atom => exact h
  | neg a t => exact t h
  | imp a b t u | iff a b t u => exact ⟨t h.1,u h.2⟩
  | all i a t =>
    by_cases e : k = i
    · exact .inl e
    · exact .inr ⟨member_fresh e,t (h.resolve_left e)⟩
  | bd i j a t => exact ⟨h.1,h.2.imp_right t⟩

variable {D : Type} {R : Ops D} (b : R.Basic) (h : PInduction R) (hl : Means R lengthF)

theorem rel_atom (U : Domain R) (σ : Val U.El) (a : SIT.Atom) :
    R.graphs.atomic (U.lift σ) a ↔ U.ops.graphs.atomic σ a := by
  cases a <;> simp only [Str.atomic,Functional.Ops.graphs,Domain.lift,
    Domain.ops,Functional.Ops.succ,Subtype.ext_iff]

include hl

theorem rel_sat (a : Fm) (hw : a.WF) (σ : Val (inner b h).El) :
    R.graphs.sat ((inner b h).lift σ) (rel a) ↔ (inner b h).ops.graphs.sat σ a := by
  induction a generalizing σ with
  | hole i => cases i
  | atom a => exact rel_atom _ σ a
  | neg a t => exact not_congr (t hw σ)
  | imp a c t u => exact imp_congr (t hw.1 σ) (u hw.2 σ)
  | iff a c t u => exact iff_congr (t hw.1 σ) (u hw.2 σ)
  | all i a t =>
    simp only [rel, Str.sat, member_iff b h hl, set_self]
    constructor
    · intro f x
      apply (t hw _).mp
      rw [Domain.lift_set]
      exact f _ x.2
    · intro f x hx
      have v := (t hw _).mpr (f ⟨x,hx⟩)
      rw [Domain.lift_set] at v
      exact v
  | bd i j a t =>
    simp only [rel, Str.sat, set_other (Ne.symm hw.1)]
    constructor
    · intro f x hx
      apply (t hw.2 _).mp
      rw [Domain.lift_set]
      exact f x.val hx
    · intro f x hx
      let y : (inner b h).El := ⟨x,initial_inner b h (σ j).2 hx⟩
      have v := (t hw.2 _).mpr (f y hx)
      rw [Domain.lift_set] at v
      exact v

theorem rel_valid {a : Fm} (hw : a.WF) (hc : ∀ i, a.Fresh i)
    (p : (inner b h).ops.graphs.Valid a) : R.graphs.Valid (rel a) := by
  intro σ
  let τ : Val (inner b h).El := fun _ => (inner b h).ops.zero
  apply (R.graphs.sat_free (rel a) _ (σ := (inner b h).lift τ)).mp
  · exact (rel_sat b h hl a hw τ).mpr (p τ)
  exact fun i h => (h (rel_fresh _ (hc i))).elim

end Blocks.Cut

