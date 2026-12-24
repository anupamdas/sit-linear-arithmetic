import SIT.SharpCompile
import SIT.SharpUniform

/-!
# The two input slots of the zero-level proof predicate

A single bounded functional definition over all zero-level worlds gives
a single closed-off relational test over all zero-level worlds. Translation
is independent of the proof code, candidate conclusion and model.
-/
namespace SIT.Sharp
open FragBuss FragPresentation FragLengthGraph Semantics Form
open FragU (close close_wf close_fresh place env cleanLength)
noncomputable section

abbrev Relation := ∀ m : World, m.D → m.D → Prop
def Exact (P : Relation) (a : Fm) :=
  ∀ (m : World) (σ : Val m.D), m.M.sat σ a ↔ P m (σ 3) (σ 2)

variable {P : Relation} {a : Fm}

theorem Exact.close_all (h : Exact P a) (l : List Nat) : Exact P (close l a) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    rw [close]
    split
    · exact ih
    · rename_i e
      have hi := not_or.mp e
      intro m σ
      simp only [Str.sat,ih m,set_other (Ne.symm hi.1),set_other (Ne.symm hi.2)]
      exact ⟨fun g => g (σ i),fun g _ => g⟩

theorem placed (h : ∀ (m : World) (σ : Val m.D), m.M.sat σ a ↔ P m (σ 5) (σ 6)) :
    Exact P (place a) := by
  intro m σ
  simp only [place,Form.eq,Str.sat,Str.atomic,h m,set_self,set_other (by decide : 3 ≠ 5),
    set_other (by decide : 2 ≠ 5),set_other (by decide : 2 ≠ 6),set_other (by decide : 5 ≠ 6)]
  exact ⟨fun g => g _ rfl _ rfl,by rintro g _ rfl _ rfl; exact g⟩

/-- One graph, on ordinary Fm syntax, working in all zero-level worlds. -/
theorem graph (P : Relation) {f : Formula} (hb : f.bounded = true)
    (h : ∀ m, DefinesTwo m.O (P m) f) : ∃ t : Graph.Test, Exact P t.check := by
  have e : Below 7 env := by
    refine ⟨by decide,?_⟩
    intro i
    unfold env
    split <;> decide
  obtain ⟨a,_,wa,_,v⟩ := Compiler.compile cleanLength (fun m => m.hl) f hb e
  have w : (place a).WF := ⟨trivial,trivial,wa⟩
  have d : Exact P (place a) := placed fun m σ => (v m σ).trans ((h m).2 (σ ∘ env))
  refine ⟨⟨_,close_wf w (place a).vars,?_⟩,d.close_all _⟩
  intro i hi hj
  apply close_fresh hi hj
  exact Classical.or_iff_not_imp_left.mpr Form.fresh_of_not_mem_vars

structure Representation (P : Relation) where
  test : Graph.Test
  functional : Formula
  reads : Exact P test.check
  bounded : functional.bounded = true
  correct : ∀ m, DefinesTwo m.O (P m) functional

theorem representable (P : Relation) (h : Uniform.Pred Uniform.twoInputs (fun m x => P m x.1 x.2)) :
    Nonempty (Representation P) := by
  obtain ⟨f,hf,g⟩ := Uniform.binary P h
  obtain ⟨t,v⟩ := graph P hf g
  exact ⟨t,f,v,hf,g⟩


end
end SIT.Sharp
