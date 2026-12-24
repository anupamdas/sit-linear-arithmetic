import SIT.FragCheckPreserve

/-!
# From one replacement to its children

These are one-step equations on a binary relation between literal source
and destination words. They neither presume a standard derivation of the
relation nor impose any bound on the number of replacements.
-/
namespace SIT.FragCheck.Guarded
open FragTable FragScan FragMatrixScan FragPresentation Words
open Fold (W)
open Pattern (Occurs)
noncomputable section
variable {m : Model} {a a' b b' x y g : W m} {L : Fm} {k : Nat}

local notation "F" => FragScan.Grammar.tallies.form m

inductive Shape (L : Fm) (S : W m → W m → Prop) : W m → W m → Prop
  | same {a} : (F) a → Shape L S a a
  | omit {a} : (F) a → Shape L S a (fallback m)
  | neg {a a'} : S a a' → Shape L S (m.R.word [.neg] ⋄ a) (m.R.word [.neg] ⋄ a')
  | imp {a a' b b'} : S a a' → S b b' →
      Shape L S (m.R.word [.imp] ⋄ a ⋄ b) (m.R.word [.imp] ⋄ a' ⋄ b')
  | iff {a a' b b'} : S a a' → S b b' →
      Shape L S (m.R.word [.iff] ⋄ a ⋄ b) (m.R.word [.iff] ⋄ a' ⋄ b')
  | bd {a a' x y} : S a a' → x.isName → y.isName →
      Shape L S (m.R.word [.bd] ⋄ x ⋄ y ⋄ a) (m.R.word [.bd] ⋄ x ⋄ y ⋄ a')
  | bind {a a' x g} : S a a' → x.isName → (F) g →
      Shape L S (m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g ⋄ a)
        (m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g ⋄ a')
  | unrecognized {a a' x} : S a a' → x.isName → NoGuard L x a →
      Shape L S (m.R.word [.all] ⋄ x ⋄ a) (m.R.word [.all] ⋄ x ⋄ a')

private theorem at_head (t : Tok) (h : Occurs m.stream a b) :
    Occurs m.stream a (m.R.word [t] ⋄ b) ∧
      m.R.LT a.scale (m.R.word [t] ⋄ b).scale := by
  obtain ⟨l,r,e⟩ := h
  refine ⟨(show Occurs m.stream a b from ⟨l,r,e⟩).right _,?_⟩
  have q : m.M.le a.scale b.scale := by
    rw [e]
    exact m.R.trans (FragWord.Word.left_le_cat_scale m.ind _ r)
      (FragWord.Word.right_le_cat_scale m.ind l _)
  exact m.R.lt_of_le_of_lt q (FragWord.Word.right_lt_cat_scale m.ind _ _ (One.ne rfl))

theorem Shape.preserves {S : W m → W m → Prop} (s : Shape L S a a')
    (ih : ∀ {b b'}, S b b' → (Occurs m.stream b a ∧ m.R.LT b.scale a.scale) →
      Occurs m.stream b' a' → Preserves L k b b') : Preserves L k a a' := by
  cases s with
  | same h => exact .same h
  | «omit» h => exact .omit h
  | neg h => exact .neg (ih h (at_head _ (.self _ _)) ((Occurs.self _ _).right _))
  | imp h g =>
    exact .imp (ih h (at_head _ ((Occurs.self _ _).left _)) (((Occurs.self _ _).left _).right _))
      (ih g (at_head _ ((Occurs.self _ _).right _)) (((Occurs.self _ _).right _).right _))
  | iff h g =>
    exact .iff (ih h (at_head _ ((Occurs.self _ _).left _)) (((Occurs.self _ _).left _).right _))
      (ih g (at_head _ ((Occurs.self _ _).right _)) (((Occurs.self _ _).right _).right _))
  | bd h hx hy =>
    exact .bd (ih h (at_head _ (((Occurs.self _ _).right _).right _))
      ((((Occurs.self _ _).right _).right _).right _)) hx hy
  | bind h hx hg =>
    exact .bind (ih h (at_head _ ((((Occurs.self _ _).right _).right _).right _))
      (((((Occurs.self _ _).right _).right _).right _).right _)) hx hg
  | unrecognized h hx fail =>
    exact .unrecognized (ih h (at_head _ ((Occurs.self _ _).right _))
      (((Occurs.self _ _).right _).right _)) hx fail

end
end SIT.FragCheck.Guarded
