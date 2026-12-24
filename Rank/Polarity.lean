import Rank.Compound

/-!
# Equality of the quantified states with the old fold and bound check
-/

namespace Rank.Positive

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Rank.Print
open scoped SIT.Sharp
open SIT.FragLengthGraph (lengthF)
noncomputable section
variable {M : FragTable.Model} {w x y z a b t : X M} {i k : ℕ} {e : Bool} {Γ : Ctx M.D}


open Sharp.Grammar
open Sharp.MatrixScan (WellBounds Closed)
open FragCheck

theorem quantified (x : X M) (e : Bool) (k : ℕ) :
    Guarded.quantified M lengthF k e x ↔
      jump e k ≠ 0 ∧ Guarded.holds M lengthF (jump e k) false x := by
  cases e <;> cases k <;> simp [Guarded.quantified,Guarded.prior,jump]
  omega

theorem bd (p : x.isName) (q : y.isName) (t : Formed a) (e : Bool) (k : ℕ) :
    pass (tag (H M) .bd ⋄ x ⋄ y ⋄ a) e k ↔
      jump e k ≠ 0 ∧ x ≠ y ∧ pass a false (jump e k) := by
  have v := (form_iff _).mp (tallies.form_bd p q t)
  refine (and_congr (WellBounds.bd_iff p q)
    ((Guarded.bd v p q ((form_iff a).mp t) lengthF k e).trans (quantified a e k))).trans ?_
  exact ⟨fun g => ⟨g.2.1,g.1.1,g.1.2,g.2.2⟩,fun g => ⟨⟨g.2.1,g.2.2.1⟩,g.1,g.2.2.2⟩⟩

theorem bind (p : x.isName) (q : Formed a) (e : Bool) (k : ℕ) :
    pass (tag (H M) .all ⋄ x ⋄ a) e k ↔
    ∃ g d, a = tag (H M) .imp ⋄ g ⋄ d ∧ Formed g ∧ Sharp.Syntax.Guard lengthF x g ∧
      Formed d ∧ pass d e k := by
  have v := (form_iff _).mp (tallies.form_all p q)
  have t := Guarded.all v p lengthF k e
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨g,d,y,u,z,f,j⟩ := t.mp h
    have z' : a = tag (H M) .imp ⋄ g ⋄ d := y
    rw [z'] at w
    exact ⟨g,d,y,(form_iff (M := M) _).mpr u,z,(form_iff (M := M) _).mpr f,w.right.right.right.right,j⟩
  · rintro ⟨g,d,rfl,u,z,f,h,j⟩
    have good := (Sharp.Syntax.guard_valid FragU.cleanLength z).2.2.1
    refine ⟨?_,t.mpr ⟨g,d,rfl,(form_iff g).mp u,z,(form_iff d).mp f,j⟩⟩
    exact (WellBounds.tag (by decide : Tok.all ≠ .bd)).mpr
      ((WellBounds.cat_iff (Closed.name p)).mpr ⟨.name p,
        (WellBounds.tag (by decide : Tok.imp ≠ .bd)).mpr
          ((WellBounds.cat_iff u.closedScan).mpr ⟨good,h⟩)⟩)

def rating (M : FragTable.Model) (i : ℕ) : Rating (H M) (.ind i) where
  val := pass
  atom t e k _ := atom t e k
  neg t e k _ := negative t e k
  imp t v e k _ := binary t v e k
  equiv t v e k _ := equiv t v e k
  bind t v e k _ := bind t v e k
  bd p q t e k _ := bd p q t e k
  bits w e k _ := signs w e k


end
end Rank.Positive

