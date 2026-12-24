import Rank.AddedCost

/-!
# Vacuity at every fixed variable other than the displayed free one
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {P Q : Type} {f : P → T m} {A B : Form P}


open Form

theorem start_form (m : Engine) [Engine.Wide m] : Formed (start m) :=
  ((Sharp.Recast.anchor (W0 m)).form ((W0 m).R.word_code _)).mpr ⟨_,rfl⟩

theorem inkForm (f : P → T m) (h : ∀ i, Formed (f i)) (A : Form P) : Formed (ink f A) :=
  (Sharp.Syntax.closed (W0 m)).print_form h A

theorem push_form (h : Formed w) (b : Bool) : Formed (push b w) := by
  let f := fun _ : Unit => w
  rw [← show write f (attach b ()) = push b w from attach_eq f () b]
  exact inkForm f (fun _ => h)
    ((attach b ()).subst insertAt)

theorem number_form (x : m.X) : Formed (number x) := by
  refine (numerals (Part.id m).term).formed.strong ?_
  intro j _ prev
  by_cases z : j = 0
  · rw [z,number_zero]; exact start_form _
  rw [number_ne z]
  exact push_form (prev _ (shorter z)) _

omit [Engine.Wide m] in
theorem attach_fresh (b : Bool) (i : P) {j : ℕ} (e : j ≠ 0) : (attach b i).Fresh j := by
  by_cases h : j=1
  · exact Or.inl h
  apply Or.inr
  refine ⟨?_,h⟩
  cases b with
  | false => simp [dbl,embed,subst,Fresh,Atom.vars,e,h]
  | true =>
    by_cases l : j=2
    · exact Or.inl l
    simp [dbl,ex,conj,embed,subst,Fresh,Atom.vars,e,h,l]

omit [Engine.Wide m] in
theorem attach_wf (b : Bool) (i : P) : (attach b i).WF := by
  cases b <;> simp [attach,ex,conj,dbl,WF]

def vacuity (i : ℕ) (w : T m) := im w (al (letter m i) w)

theorem Vac.step (l : Large s) (h : Tiny s (size w)) (p : Formed w) (b : Bool)
    (i : ℕ) (d : i ≠ 0) : After s (vacuity i w) (vacuity i (push b w)) := by
  let f : Unit → T m := fun _ => w
  have a : Batch s f := ⟨l,fun _ => h,fun _ => p⟩
  let x := vacuity i w
  have H := a.follows x
  have g := a.self (imp (hole () 0) (all i (hole () 0)))
  have y := H.vac_subst insertAt (attach_wf b ()) (attach_fresh b () d)
  have k : After s x (vacuity i (write f (attach b ()))) := by
    apply y
    intro u t z
    cases u
    unfold insertAt Logic.atVar
    split
    · exact g
    exact H.vac_all _ (.inr (H.vac_imp
      (H.atomVac _ _ (by simp [Atom.vars,d,z])) g))
  rw [attach_eq] at k
  exact k

theorem number_vac (h : Large s) (a : Fits s x) : Vac s (number x) := by
  intro i e
  have q := numerals (Part.id m).term
  apply Brief.bits (f := fun y => vacuity i (number y)) h a
  · exact (WD.fixed _).cat (q.cat ((WD.fixed _).cat ((WD.fixed _).cat q)))
  · rw [number_zero]
    have b : Batch s (fun _ : Unit => start m) :=
      ⟨h,fun _ => tiny_literal h _,fun _ => start_form _⟩
    exact b.modal.atomVac (.zero 0) i (by simp [Atom.vars,e])
  intro v b z
  rw [number_ne z]
  exact Vac.step h (number_tiny h (a.mono ((hle _).trans b))) (number_form _) _ _ e


end
end Rank.Gap

