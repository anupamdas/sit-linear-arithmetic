import Blocks.Inner

/-!
# One explicit parameter-free arithmetic definition of the segment

Use the project's own length graph. Only variable zero is free in the
definition. No segment guard occurs in the ordinary proof predicate.
-/
namespace Blocks.Cut
open SIT SIT.Semantics SIT.FragBuss SIT.FragPresentation SIT.FragLengthGraph SIT.Form

def within (i : Nat) := ex 7 (Instr.guard lengthF i (.sharp 7))

def segment : Fm :=
  conj (within 0) (all 5 (imp (within 5)
    (ex 6 (conj (.atom (.mul 0 5 6)) (within 6)))))

def member (i : Nat) : Fm :=
  if i = 0 then segment else all 0 (imp (Form.eq 0 i) segment)

theorem within_wf (i : Nat) : (within i).WF := Instr.wf length_wf _ _

theorem segment_wf : segment.WF := by simp [segment,conj,ex,WF,within_wf]

theorem member_wf (i : Nat) : (member i).WF := by
  unfold member; split <;> simp [segment_wf,WF,Form.eq]

theorem within_fresh {i k : Nat} (e : k ≠ i) : (within i).Fresh k := by
  by_cases h7 : k = 7
  · exact Or.inl h7
  right
  by_cases h4 : k = 4
  · exact Or.inl h4
  right
  change (Instr.sizeGraph _ _ _).Fresh k ∧ _
  refine ⟨?_,by simp [Fresh,SIT.Atom.vars,e,h4]⟩
  by_cases h2 : k = 2
  · exact .inl h2
  right
  refine ⟨by simp [Form.eq,Fresh,SIT.Atom.vars,h7,h2],?_⟩
  by_cases h3 : k = 3
  · exact .inl h3
  exact .inr ⟨by simp [Form.eq,Fresh,SIT.Atom.vars,h4,h3], length_fresh k h2 h3⟩

theorem segment_fresh {k : Nat} (e : k ≠ 0) : segment.Fresh k := by
  refine ⟨within_fresh e,?_⟩
  by_cases h5 : k = 5
  · exact Or.inl h5
  right
  refine ⟨within_fresh h5,?_⟩
  by_cases h6 : k = 6
  · exact Or.inl h6
  right
  exact ⟨by simp [Fresh,SIT.Atom.vars,e,h5,h6],within_fresh h6⟩

theorem member_fresh {k i : Nat} (e : k ≠ i) : (member i).Fresh k := by
  unfold member
  split
  · rename_i h
    exact segment_fresh (h ▸ e)
  · by_cases z : k = 0
    · exact .inl z
    · exact .inr ⟨by simp [Form.eq,Fresh,SIT.Atom.vars,e,z],segment_fresh z⟩

variable {D : Type} {R : Ops D} (b : R.Basic) (h : PInduction R) (hl : Means R lengthF)

include hl in
theorem within_iff (σ : Val D) (i : Nat) (h4 : i ≠ 4) (h7 : i ≠ 7) :
    R.graphs.sat σ (within i) ↔ ∃ z, R.le (σ i) (R.len z) := by
  simp only [within,Str.sat_ex,Instr.guard,Str.sat,Str.atomic,
    Instr.size_sat hl _ (by decide : 7 ≠ 2) (by decide : 4 ≠ 2) (by decide : 4 ≠ 3),
    set_self,set_other h4,set_other h7,set_other (by decide : 7 ≠ 4)]
  exact exists_congr fun _ => ⟨fun g => g _ rfl,by rintro f _ rfl; exact f⟩

include hl

theorem segment_iff (σ : Val D) :
    R.graphs.sat σ segment ↔ (inner b h).mem (σ 0) := by
  refine Iff.trans ?_ (J_formula b h (σ 0)).symm
  simp only [segment,Str.sat_conj,Str.sat,Str.sat_ex,
    within_iff hl _ 0 (by decide) (by decide),
    within_iff hl _ 5 (by decide) (by decide),
    within_iff hl _ 6 (by decide) (by decide)]
  simp [Str.atomic,Functional.Ops.graphs,Semantics.set]

theorem member_iff (i : Nat) (σ : Val D) :
    R.graphs.sat σ (member i) ↔ (inner b h).mem (σ i) := by
  unfold member
  split
  · subst i; exact segment_iff b h hl σ
  · rename_i e
    simp only [Str.sat,Form.eq,Str.atomic,segment_iff b h hl,set_other e,set_self]
    exact ⟨fun g => g _ rfl,by rintro f _ rfl; exact f⟩

end Blocks.Cut

