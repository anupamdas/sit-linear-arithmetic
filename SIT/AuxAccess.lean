import SIT.AuxLinden

/-!
# Quantifiers in canonical worlds

The relation for a single variable is an equivalence relation. It preserves
well-formed formulas without a free occurrence of that variable. Both
facts follow directly from object-theory derivations.
-/

namespace SIT.Aux
variable {P : Type}
open Form

variable {b : List Fm} {w u t : World P b} {x : Nat} {a : Form P}

theorem Rel.refl (w : World P b) (x : Nat) : Rel x w w := by
  intro A h
  exact w.mp (w.ax (.t x A)) h

theorem Rel.trans (r : Rel x w u) (s : Rel x u t) : Rel x w t := by
  intro A h
  have h₄ : w.holds (all x (all x A)) := w.mp (w.ax (.four x A)) h
  exact s A (r _ h₄)

theorem Rel.symm (r : Rel x w u) : Rel x u w := by
  intro A h
  apply Classical.byContradiction
  intro ha
  have h₁ : ¬ w.holds (all x A) := fun h' => ha (Rel.refl w x A h')
  have h₂ : w.holds (all x (neg (all x A))) :=
    w.mp (w.ax (.five x A)) ((w.neg _).mpr h₁)
  exact (u.neg _).mp (r _ h₂) h

theorem Rel.preserve (r : Rel x w u) (wf : a.WF) (hf : a.Fresh x) :
    w.holds a ↔ u.holds a := by
  have vac := Provable.vac_of_fresh (b := b) wf hf
  exact ⟨fun h => r a (w.mp (w.thm vac) h),
    fun h => r.symm a (u.mp (u.thm vac) h)⟩

/-- Commutation of existentials follows from commutation of the universals
    applied to the negated matrix. It needs no witness construction. -/
theorem World.ex_comm (w : World P b) (x y : Nat) (a : Form P) :
    w.holds (ex x (ex y a)) → w.holds (ex y (ex x a)) := by
  let k := HProp.hilbertModal b P
  have h₁ : Provable b ((all y (Form.neg (ex x a))).imp (all y (all x (Form.neg a)))) :=
    k.allMono (k.doubleNegElim _) y
  have h₂ := k.chain h₁ (k.comm y x (Form.neg a))
  have h₃ : Provable b ((all y (Form.neg (ex x a))).imp (all x (Form.neg (ex y a)))) :=
    k.chain h₂ (k.allMono (k.doubleNegIntro _) x)
  exact (w.imp _ _).mp (w.thm (k.mp (k.cp _ _) h₃))

/-- Propositional derivations from the universal consequences at w lift
    back under the same variable by distribution. Only outright theorems
    are generalized. -/
theorem World.all_of_ded (w : World P b) (x : Nat) {a : Form P}
    (h : Ded b (fun z => w.holds (all x z)) a) : w.holds (all x a) := by
  induction h with
  | thm ht => exact w.thm (Provable.gen x ht)
  | hyp hh => exact hh
  | mp _ _ ih ia => exact w.mp (w.mp (w.ax (.dist x _ _)) ih) ia

/-- Truth of a universal quantification in the canonical frame. -/
theorem World.all_iff [Index P] (w : World P b) (x : Nat) (a : Form P) :
    w.holds (all x a) ↔ ∀ u, Rel x w u → u.holds a := by
  constructor
  · exact fun h _ r => r a h
  · intro h
    apply Classical.byContradiction
    intro hnot
    have nd : ¬ Ded b (fun z => w.holds (all x z)) a :=
      fun hd => hnot (w.all_of_ded x hd)
    obtain ⟨u, r, na⟩ := extend nd
    exact na (h u r)

/-- The existential dual gives a possibly different canonical world. -/
theorem World.ex_iff [Index P] (w : World P b) (x : Nat) (a : Form P) :
    w.holds (ex x a) ↔ ∃ u, Rel x w u ∧ u.holds a := by
  rw [Form.ex, w.neg, w.all_iff]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hno
    exact h (fun u r => (u.neg _).mpr (fun ha => hno ⟨u, r, ha⟩))
  · rintro ⟨u,r,hu⟩ h
    exact (u.neg _).mp (h u r) hu

end SIT.Aux
