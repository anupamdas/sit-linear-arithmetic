import SIT.FragSchemaFixed

/-!
# A common standard depth for every input axiom and the conclusion

The first eight formula levels suffice for all schematic instances.
Literal axioms and the prescribed conclusion are covered by their
standard heights. The exponent and marking masks can consequently
depend only on the theory's finite axiom list and the conclusion.
-/

namespace SIT.FragCheck.Pattern
open Words FragModal Marking
variable {T : Theory} {m : Model T} {hp : T.Positive}
    {f q : m.R.Word → Prop} {F : m.R.Word → m.R.Word}
    {n k : Nat} {x y : m.R.Word}

theorem Frame.succDepth (h : Frame hp f F n x y) : Frame hp f F (n+1) x y := by
  induction h with
  | hole g => exact .hole g
  | zero a => exact .zero a
  | eq a b => exact .eq a b
  | succ a b => exact .succ a b
  | le a b => exact .le a b
  | add a b c => exact .add a b c
  | mul a b c => exact .mul a b c
  | neg _ ih => exact .neg ih
  | imp _ _ ih jh => exact .imp ih jh
  | iff _ _ ih jh => exact .iff ih jh
  | all a _ ih => exact .all a ih
  | bd a b _ ih => exact .bd a b ih

theorem Frame.increase (h : Frame hp f F n x y) (e : n ≤ k) : Frame hp f F k x y := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih.succDepth

theorem height_mem {a : Fm} {b : List Fm} (h : a ∈ b) : height a ≤ (b.map height).sum := by
  induction b with
  | nil => contradiction
  | cons c b ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem Frame.conclusion (hp : T.Positive) (A : Fm) :
    Frame hp f F (depth T.axioms A) (m.R.word (word A)) (m.R.word (word A)) :=
  Frame.fixed hp A (by unfold depth; omega)

theorem Preserves.frame (h : Preserves f q F)
    (hx : (syntaxTests m f q).ax hp x) (A : Fm) :
    ∃ y, Frame hp f F (depth T.axioms A) x y ∧ (syntaxTests m f q).ax hp y := by
  rcases h.ax_frame hp hx with ⟨z,hz,g⟩ | ⟨a,ha,rfl⟩
  · exact ⟨z,hz.increase (by unfold depth; omega),g⟩
  · exact ⟨_,Frame.fixed hp a (by have := height_mem ha; unfold depth; omega),hx⟩

theorem Preserves.ax_depth (h : Preserves f q F) (A : Fm)
    (hx : (syntaxTests m f q).ax hp x)
    (he : ∀ y, Frame hp f F (depth T.axioms A) x y → F x = y) :
    (syntaxTests m f q).ax hp (F x) := by
  obtain ⟨y,hy,g⟩ := h.frame hx A
  rwa [he y hy]

end SIT.FragCheck.Pattern
