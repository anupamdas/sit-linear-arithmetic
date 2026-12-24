import Bridge.NameTemplates

/-! # Correctness of the four concrete extensions in a name grid -/
namespace SIT.Sharp.Recast.Names
variable [View]
open QNames FragModal Semantics Words Form FragDef
open Syntax (block printed)
noncomputable section
variable {m : World} {W : List Nat} {q x y : m.R.Word} {z b c : Bool}

omit [View] in
theorem valid_args (hx : Valid x) (hy : Valid y) : ∀ i, Valid (args x y i) := by
  intro i
  cases i
  · exact hx
  · exact hy

namespace Programs
variable (p : Programs W)
include p

theorem start (h : Good q) :
    m.stream.accept (labels m)
      (q ⋄ block (fun _ : Bool => m.R.word (word initialBody)) p.first)
      (certificate true (wrappedWord W (m.R.word (word initialBody)))) := by
  have a := p.first_ok m q (fun _ => m.R.word (word initialBody)) h
    (fun _ => (Valid.initial m).1) (fun _ => (Valid.initial m).2)
    (fun t e => False.elim (List.not_mem_nil e))
  rw [print_initial]
  unfold printed at a
  rw [Model.print_embed] at a
  exact a

theorem advance (h : Good q) (hx : Valid x)
    (c : m.stream.member q (certificate z (wrappedWord W x))) (b : Bool) :
    m.stream.accept (labels m) (q ⋄ block (fun _ : Bool => x) (p.digit z b))
      (certificate (z && !b) (wrappedWord W (nextWord W b x))) := by
  have a := p.digit_ok z b m q (fun _ => x) h (fun _ => hx.1) (fun _ => hx.2)
  rw [print_advanced] at a
  apply a
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  rw [print_certified]
  exact c

theorem opposite (h : Good q) (hx : Valid x) (hy : Valid y)
    (cx : m.stream.member q (certificate z (wrappedWord W x)))
    (cy : m.stream.member q (certificate (!z) (wrappedWord W y))) :
    m.stream.accept (labels m) (q ⋄ block (args x y) (p.flags z))
      (separated (wrappedWord W x) (wrappedWord W y)) := by
  have u := valid_args hx hy
  have a := p.flags_ok z m q (args x y) h (fun i => (u i).1) (fun i => (u i).2)
  rw [print_different] at a
  apply a
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · rw [print_certified]
    exact cx
  · rw [print_certified]
    exact cy

theorem last (h : Good q) (hx : Valid x) (hy : Valid y) (ne : b≠c) :
    m.stream.accept (labels m) (q ⋄ block (args x y) (p.unequal b c))
      (separated (wrappedWord W (nextWord W b x)) (wrappedWord W (nextWord W c y))) := by
  have u := valid_args hx hy
  have a := p.unequal_ok b c ne m q (args x y) h (fun i => (u i).1) (fun i => (u i).2)
    (fun _ e => False.elim (List.not_mem_nil e))
  rwa [print_disjoint] at a

theorem same (h : Good q) (hx : Valid x) (hy : Valid y)
    (f : m.stream.member q (separated (wrappedWord W x) (wrappedWord W y))) (b : Bool) :
    m.stream.accept (labels m) (q ⋄ block (args x y) (p.equal b))
      (separated (wrappedWord W (nextWord W b x)) (wrappedWord W (nextWord W b y))) := by
  have u := valid_args hx hy
  have a := p.equal_ok b m q (args x y) h (fun i => (u i).1) (fun i => (u i).2)
  rw [print_disjoint] at a
  apply a
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  rwa [print_different]

end Programs

variable {Γ : Ctx m.D} {X Y : WFn m.h Γ}

theorem certificate.defn (z : Bool) (hx : WordDef m Γ X) :
    WordDef m Γ (fun i => certificate z (X i)) :=
  WordDef.printed (f:=fun i _ => X i) (fun _ => hx) _

omit [View] in
theorem separated.defn (hx : WordDef m Γ X) (hy : WordDef m Γ Y) :
    WordDef m Γ (fun i => separated (X i) (Y i)) := by
  apply WordDef.printed (f:=fun i => args (X i) (Y i))
  intro b
  cases b
  · exact hx
  · exact hy

end
end SIT.Sharp.Recast.Names
