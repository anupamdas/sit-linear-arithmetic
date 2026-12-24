import SIT.FragWordLast

/-!
# First lines by maximisation of the suffix
-/
namespace SIT.FragWord
open Semantics
variable {D : Type} {M : Str D} {R : RingOps M}

section
variable (ind : Laws M)

theorem Word.right_lt_cat_scale (u v : R.Word) (ne : u ≠ (stream R ind).empty) :
    R.LT v.scale (Word.cat ind u v).scale := by
  have h := R.lt_of_le_of_ne ((R.one_le_iff _).mpr u.scale_ne)
    (fun e => ne ((RingOps.Word.eq_empty _).mpr e.symm))
  have g := (R.mul_lt _ _ v.scale v.scale_ne).mpr h
  rw [R.one_mul] at g
  exact g

end

variable (ind : Weak M)

theorem first_sep {p : R.Word} (occ : ¬ (stream R ind).clean p) :
    let S := stream R ind
    ∃ a w, S.clean a ∧ p = S.cat (S.cat a S.sep) w := by
  let S := stream R ind
  obtain ⟨a,b,he⟩ := Classical.byContradiction occ
  have ex : ∃ q, OccursAt ind true p S.sep q :=
    ⟨_,a,b,rfl,he.trans (S.assoc a S.sep b)⟩
  obtain ⟨u,v,e,hi⟩ := maximal_occurrence ind true ex
  have ep : p = S.cat (S.cat u S.sep) v := e.trans (S.assoc _ _ _).symm
  refine ⟨u,v,?_,ep⟩
  rintro ⟨r,t,eq⟩
  have e' : p = S.cat r (S.cat S.sep (S.cat (S.cat t S.sep) v)) := by
    rw [ep,eq]
    repeat rw [S.assoc]
  have nonempty : S.cat t S.sep ≠ S.empty := fun h => S.nonempty (S.unit h).2
  exact Word.right_lt_cat_scale ind (S.cat t S.sep) v nonempty (hi _ _ e')

theorem first_line {p : R.Word} (h : (stream R ind).breakAt p) :
    let S := stream R ind
    p = S.empty ∨ ∃ a w, S.clean a ∧ p = S.cat (S.cat a S.sep) w := by
  rcases h with h | ⟨t,ht⟩
  · exact Or.inl h
  · let S := stream R ind
    exact Or.inr (first_sep ind (fun cl => cl ⟨t,S.empty,ht.trans (S.rightId _).symm⟩))

end SIT.FragWord
