import SIT.FragModalBinaryPrint

/-!
# Local matches for the chronological pass

There are three entries in the library, one for caching and one for each
name flag of generalization. These matches require only the certificates
already present, the lifted premise and the corresponding child entries.
-/
namespace SIT.FragPositive.Binary
open Semantics Form FragNode FragModal FragModal.Model FragModal.Replay
open FragName.Templates (prev certified print_prev print_line)
open FragCheck.Pattern
noncomputable section

variable {i : Nat} (hi : 1 ≤ i) {W : List Nat}

abbrev positive : (T i).Positive := FragPresentation.pos FragU.cleanLength.wf hi

def Library.attach (h : Library i W) : Rule (positive hi) :=
  ⟨Bool,premises i W,result i W,h.cache.fits (positive hi)⟩

def Library.generalize (h : Library i W) (z : Bool) : Rule (positive hi) :=
  ⟨Bool,genPrem i W z,star i (wrapped W .all),(h.gen z).fits (positive hi)⟩

def Library.kit (h : Library i W) : List (Rule (positive hi)) :=
  [h.attach hi,h.generalize hi false,h.generalize hi true]

variable {m : Model (T i)} {g : Syntax m} {q a x y : m.R.Word} {C D : Nat}
    {h : Library i W} {es : List (Rule (positive hi))}

theorem hit_cache (e : h.attach hi ∈ es)
    (hx : Printed (positive hi) g W x) (hy : Printed (positive hi) g W y)
    (sx : m.M.le x.scale (power m.R (FragModal.Replay.weight m a) (C+1)))
    (sy : m.M.le y.scale (power m.R (FragModal.Replay.weight m a) (C+1)))
    (major : (m.stream (positive hi)).member q
      (lifted (positive hi) i (combine (positive hi) W .imp x y)))
    (left : Available (positive hi) (g.labels (positive hi)) D q a
      (line (positive hi) isForm.body x))
    (right : Available (positive hi) (g.labels (positive hi)) D q a
      (line (positive hi) isForm.body y)) :
    Hit es g C D q a (arrow (positive hi) (g.labels (positive hi))
      (lifted (positive hi) i x) (lifted (positive hi) i y)) := by
  obtain ⟨u,hu,cu,lu,eu⟩ := hx
  obtain ⟨v,hv,cv,lv,ev⟩ := hy
  let f := fun j : Bool => if j then v else u
  have hf (j) : g.form (f j) := by cases j; exact hu; exact hv
  have hc (j) : (m.stream (positive hi)).clean (f j) := by cases j; exact cu; exact cv
  have hs (j) : m.M.le (f j).scale (power m.R (FragModal.Replay.weight m a) (C+1)) := by
    cases j
    · exact m.R.trans lu sx
    · exact m.R.trans lv sy
  have ep : print (positive hi) f (prev W false) = x := (print_prev _ W f _).trans eu.symm
  have er : print (positive hi) f (prev W true) = y := (print_prev _ W f _).trans ev.symm
  refine ⟨_,e,f,hf,hc,hs,?_,?_⟩
  · change print (positive hi) f (result i W) = _
    rw [result,print,print_star,print_star,ep,er]
    rfl
  intro B hb
  change B ∈ premises i W at hb
  simp only [premises,List.mem_cons,List.not_mem_nil,or_false] at hb
  change Available (positive hi) (g.labels (positive hi)) D q a (print (positive hi) f B)
  rcases hb with rfl | rfl | rfl
  · rw [print_star,print_body _ _ _ (by decide),ep,er]
    exact Available.earlier major _ _
  · rw [readCert,line_print,ep]
    exact left
  · rw [readCert,line_print,er]
    exact right

theorem hit_gen {z : Bool} (e : h.generalize hi z ∈ es)
    (hx : Printed (positive hi) g W x) (hy : Printed (positive hi) g W y)
    (sx : m.M.le x.scale (power m.R (FragModal.Replay.weight m a) (C+1)))
    (sy : m.M.le y.scale (power m.R (FragModal.Replay.weight m a) (C+1)))
    (names : Available (positive hi) (g.labels (positive hi)) D q a
      (FragName.Templates.line (positive hi) z x))
    (prevY : (m.stream (positive hi)).member q (lifted (positive hi) i y)) :
    Hit es g C D q a (lifted (positive hi) i (combine (positive hi) W .all x y)) := by
  obtain ⟨u,hu,cu,lu,eu⟩ := hx
  obtain ⟨v,hv,cv,lv,ev⟩ := hy
  let f := fun j : Bool => if j then v else u
  have hf (j) : g.form (f j) := by cases j; exact hu; exact hv
  have hc (j) : (m.stream (positive hi)).clean (f j) := by cases j; exact cu; exact cv
  have hs (j) : m.M.le (f j).scale (power m.R (FragModal.Replay.weight m a) (C+1)) := by
    cases j
    · exact m.R.trans lu sx
    · exact m.R.trans lv sy
  have ep : print (positive hi) f (prev W false) = x := (print_prev _ W f _).trans eu.symm
  have er : print (positive hi) f (prev W true) = y := (print_prev _ W f _).trans ev.symm
  refine ⟨_,e,f,hf,hc,hs,?_,?_⟩
  · change print (positive hi) f (star i (wrapped W .all)) = _
    rw [print_star,print_body _ _ _ (by decide),ep,er]
  intro B hb
  change B ∈ genPrem i W z at hb
  simp only [genPrem,List.mem_cons,List.not_mem_nil,or_false] at hb
  change Available (positive hi) (g.labels (positive hi)) D q a (print (positive hi) f B)
  rcases hb with rfl | rfl
  · rw [certified,print_line,ep]
    exact names
  · rw [print_star,er]
    exact Available.earlier prevY _ _

end
end SIT.FragPositive.Binary
