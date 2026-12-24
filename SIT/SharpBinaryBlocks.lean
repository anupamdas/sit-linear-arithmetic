import SIT.SharpBinaryPrint
import SIT.SharpNameTemplates
import SIT.SharpChronological

/-!
# Fixed literal scripts for caching and generalization

All three lists are fixed before a world is chosen. The hypotheses for
each script are the earlier lines in the same proof prefix. Its inputs
are the two raw bodies, with the prefix restored whenever they are used.
-/
namespace SIT.Sharp.Binary
open Syntax (Works Good labels printed block)
open Names (args wrappedWord certificate print_prev print_certified)
open Chronological (arrow)
open Grammar FragDef
noncomputable section

structure Programs (W : List Nat) where
  major : List F
  general : Bool → List F
  cache_ok : Works (premises W) (result W) major
  gen_ok : ∀ z, Works (genPrem W z) (star (wrapped W .all)) (general z)

variable {m : World} {W : List Nat} {q x y : m.R.Word} {z : Bool} {Γ : Ctx m.D}

theorem ready :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) → Nonempty (Programs W) := by
  obtain ⟨xs,h⟩ := library
  refine ⟨xs,?_⟩
  intro W hw g
  have l := h W hw g
  obtain ⟨ds,hd⟩ := Syntax.literal l.cache
  have e (z : Bool) := Syntax.literal (l.gen z)
  exact ⟨⟨ds,fun z => Classical.choose (e z),hd,fun z => Classical.choose_spec (e z)⟩⟩

private theorem pair_forms (hx : tallies.form m x) (hy : tallies.form m y) (i : Bool) :
    tallies.form m (args x y i) := by cases i; exact hx; exact hy

def Programs.cache (u : Programs W) (x y : m.R.Word) := block (args x y) u.major
def Programs.gen (u : Programs W) (z : Bool) (x y : m.R.Word) := block (args x y) (u.general z)

theorem Programs.cache_accept (u : Programs W) (hq : Good q)
    (hx : tallies.form m x) (hy : tallies.form m y)
    (major : m.stream.member q (lifted (combine W .imp (wrappedWord W x) (wrappedWord W y))))
    (left : m.stream.member q (Node.line Node.isForm.body (wrappedWord W x)))
    (right : m.stream.member q (Node.line Node.isForm.body (wrappedWord W y))) :
    m.stream.accept (labels m) (q ⋄ u.cache x y)
      (arrow (lifted (wrappedWord W x)) (lifted (wrappedWord W y))) := by
  let f := args x y
  have e : printed f (result W) =
      arrow (lifted (wrappedWord W x)) (lifted (wrappedWord W y)) := by
    change arrow (printed f (star (FragName.Templates.prev W false)))
      (printed f (star (FragName.Templates.prev W true))) = _
    rw [print_star,print_star,print_prev,print_prev]
    rfl
  rw [← e]
  apply u.cache_ok m q f hq (pair_forms hx hy) (fun i => (pair_forms hx hy i).1.1.clean)
  intro A h
  simp only [premises,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · rw [print_star,print_body _ _ (by decide),print_prev,print_prev]
    exact major
  · rw [readCert,Node.line_print,print_prev]
    exact left
  · rw [readCert,Node.line_print,print_prev]
    exact right

theorem Programs.gen_accept (u : Programs W) (hq : Good q)
    (hx : tallies.form m x) (hy : tallies.form m y)
    (names : m.stream.member q (certificate z (wrappedWord W x)))
    (body : m.stream.member q (lifted (wrappedWord W y))) :
    m.stream.accept (labels m) (q ⋄ u.gen z x y)
      (lifted (combine W .all (wrappedWord W x) (wrappedWord W y))) := by
  let f := args x y
  have e : printed f (star (wrapped W .all)) =
      lifted (combine W .all (wrappedWord W x) (wrappedWord W y)) := by
    rw [print_star,print_body _ _ (by decide),print_prev,print_prev]
    rfl
  rw [← e]
  apply u.gen_ok z m q f hq (pair_forms hx hy) (fun i => (pair_forms hx hy i).1.1.clean)
  intro A h
  simp only [genPrem,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · rw [print_certified]
    exact names
  · rw [print_star,print_prev]
    exact body

variable {a b : WFn m.h Γ}

theorem Programs.cache_def (u : Programs W) (ha : WordDef m Γ a) (hb : WordDef m Γ b) :
    WordDef m Γ (fun x => u.cache (a x) (b x)) :=
  WordDef.block (f := fun x => args (a x) (b x)) (by intro i; cases i; exact ha; exact hb) _

theorem Programs.gen_def (u : Programs W) (z : Bool) (ha : WordDef m Γ a) (hb : WordDef m Γ b) :
    WordDef m Γ (fun x => u.gen z (a x) (b x)) :=
  WordDef.block (f := fun x => args (a x) (b x)) (by intro i; cases i; exact ha; exact hb) _

theorem lifted_def (ha : WordDef m Γ a) : WordDef m Γ (fun x => lifted (a x)) :=
  WordDef.printed (f := fun x (_ : Unit) => a x) (fun _ => ha) _

end
end SIT.Sharp.Binary
