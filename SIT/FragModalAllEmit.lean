import SIT.FragModalAll

/-! # Literal parent proof and local budget for the ordinary universal clauses -/
namespace SIT.FragPositive.Quantifier
open Semantics Form FragNode FragModal FragModal.Model FragModal.Replay
open FragName.Templates (prev arg certified print_prev print_line numeral deny)
open FragCheck.Pattern
open Binary (Printed readCert combine)
open FragCalc.Stable (Rate)
noncomputable section
variable {i C D E : Nat} {W : List Nat} {hp : (T i).Positive}
    {m : Model (T i)} {g : Syntax m} {q a x y : m.R.Word}

theorem extra_print (hp : (T i).Positive) (W : List Nat) (f : Bool → m.R.Word)
    (k : Mode) :
    print hp f ((extra k).subst (pass W 0)) =
      if k = .absent then deny hp 1 (print hp f (prev W false))
      else line hp isForm.body (print hp f (prev W true)) := by
  unfold extra
  split
  · have h : pass W 0 false 0 = prev W false := rfl
    simp only [deny,subst,subst_embed,h,print,print_embed]
  · rw [Binary.checked_subst,readCert,line_print]

theorem emit {k : Mode} {z : Bool}
    (rate : Rate hp C D E (assumptions k z W) (output k W))
    (c : Closed hp g) (hq : Good hp (g.labels hp) q)
    (hx : Printed hp g W x) (hy : Printed hp g W y)
    (sx : m.M.le x.scale (power m.R (FragModal.Replay.weight m a) (C+1)))
    (sy : m.M.le y.scale (power m.R (FragModal.Replay.weight m a) (C+1)))
    (names : Available hp (g.labels hp) D q a (FragName.Templates.line hp z x))
    (form : Available hp (g.labels hp) D q a (line hp isForm.body y))
    (typed : Available hp (g.labels hp) D q a (line hp (field k).graph.body y))
    (excluded : k = .absent → Available hp (g.labels hp) D q a (deny hp 1 x)) :
    Emits hp (g.labels hp) E q a
      (line hp (field k).graph.body (combine hp W .all x y)) := by
  obtain ⟨u,hu,cu,lu,eu⟩ := hx
  obtain ⟨v,hv,cv,lv,ev⟩ := hy
  let f := fun j : Bool => if j then v else u
  have hf (j) : g.form (f j) := by cases j; exact hu; exact hv
  have hc (j) : (m.stream hp).clean (f j) := by cases j; exact cu; exact cv
  have hs (j) : m.M.le (f j).scale (power m.R (FragModal.Replay.weight m a) (C+1)) := by
    cases j
    · exact m.R.trans lu sx
    · exact m.R.trans lv sy
  have ep : print hp f (prev W false) = x := (print_prev _ W f _).trans eu.symm
  have er : print hp f (prev W true) = y := (print_prev _ W f _).trans ev.symm
  have h := rate c (f := f) hq hf hc hs
  rw [output,FragName.Templates.arg,line_print,Binary.print_body hp W .all rfl,ep,er] at h
  apply h
  intro B hb
  simp only [assumptions,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · rw [certified,print_line,ep]
    exact names
  · rw [readCert,line_print,er]
    exact form
  · rw [FragName.Templates.arg,line_print,er]
    exact typed
  · rw [extra_print,ep,er]
    split
    · exact excluded ‹_›
    · exact form

end
end SIT.FragPositive.Quantifier
