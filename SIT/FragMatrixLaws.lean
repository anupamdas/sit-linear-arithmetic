import SIT.FragMatrixScan
import SIT.FragCheckIntro

/-! Constructor equations for the induction side conditions. The hypotheses
on children are only the boundary conditions and presence of complete
names after bounded quantifiers. No standard tree is extracted. -/
namespace SIT.FragMatrixScan
open Semantics.RingOps Words FragScan FragCheck.Pattern.Printed
open FragTable (Model)
variable {m : Model} {x y z a b : m.R.Word}

structure Laws (w : m.R.Word) (bounded absent : Prop) : Prop where
  ends : Ends w
  closed : Closed w
  bound_iff : Bounded w ↔ bounded
  absent_iff : Absent w ↔ absent

namespace Laws
variable {P Q R S : Prop}

theorem of_word (he : Ends x) (hc : Closed x) :
    Laws x (Bounded x) (Absent x) := ⟨he,hc,Iff.rfl,Iff.rfl⟩

theorem name (hx : x.isName) : Laws x True (x ≠ m.R.word (varWord 1)) :=
  ⟨Ends.name hx,Closed.name hx,iff_true_intro (Bounded.name hx),Absent.name_iff hx⟩

theorem cat (hx : Laws x P Q) (hy : Laws y R S) :
    Laws (x ⋄ y) (P ∧ R) (Q ∧ S) :=
  ⟨hx.ends.cat hy.ends,hx.closed.cat hy.closed,
    (Bounded.cat_iff hx.closed).trans (and_congr hx.bound_iff hy.bound_iff),
    (Absent.cat_iff hx.ends).trans (and_congr hx.absent_iff hy.absent_iff)⟩

theorem tag (hx : Laws x P Q) {d : Tok}
    (ht : d ≠ .tick) (hb : d ≠ .bd) (ha : d ≠ .all) :
    Laws (m.R.word [d] ⋄ x) P Q := by
  have te := Ends.token (m := m) ht
  have tc := Closed.token (m := m) hb
  exact ⟨te.cat hx.ends,tc.cat hx.closed,
    (Bounded.cat_iff tc).trans ((and_iff_right (Bounded.token ha hb)).trans hx.bound_iff),
    (Absent.cat_iff te).trans ((and_iff_right (Absent.token ht)).trans hx.absent_iff)⟩

theorem two_names (hx : x.isName) (hy : y.isName) :
    Laws (x ⋄ y) True (x ≠ m.R.word (varWord 1) ∧ y ≠ m.R.word (varWord 1)) := by
  simpa only [and_self] using (name hx).cat (name hy)

theorem three_names (hx : x.isName) (hy : y.isName) (hz : z.isName) :
    Laws ((x ⋄ y) ⋄ z) True (x ≠ m.R.word (varWord 1) ∧ y ≠ m.R.word (varWord 1) ∧
      z ≠ m.R.word (varWord 1)) := by
  simpa only [and_self,and_assoc] using (two_names hx hy).cat (name hz)

theorem zero (hx : x.isName) :
    Laws (zeroW (FragBuss.positive (Nat.le_refl 1)) m.h.toGraphModel x) True (x ≠ m.R.word (varWord 1)) :=
  (name hx).tag (by decide) (by decide) (by decide)

theorem eq (hx : x.isName) (hy : y.isName) :
    Laws (eqW (FragBuss.positive (Nat.le_refl 1)) m.h.toGraphModel x y) True (x ≠ m.R.word (varWord 1) ∧ y ≠ m.R.word (varWord 1)) :=
  (two_names hx hy).tag (by decide) (by decide) (by decide)

theorem succ (hx : x.isName) (hy : y.isName) :
    Laws (succW (FragBuss.positive (Nat.le_refl 1)) m.h.toGraphModel x y) True (x ≠ m.R.word (varWord 1) ∧ y ≠ m.R.word (varWord 1)) :=
  (two_names hx hy).tag (by decide) (by decide) (by decide)

theorem le (hx : x.isName) (hy : y.isName) :
    Laws (leW (FragBuss.positive (Nat.le_refl 1)) m.h.toGraphModel x y) True (x ≠ m.R.word (varWord 1) ∧ y ≠ m.R.word (varWord 1)) :=
  (two_names hx hy).tag (by decide) (by decide) (by decide)

theorem add (hx : x.isName) (hy : y.isName) (hz : z.isName) :
    Laws (addW (FragBuss.positive (Nat.le_refl 1)) m.h.toGraphModel x y z) True (x ≠ m.R.word (varWord 1) ∧ y ≠ m.R.word (varWord 1) ∧
      z ≠ m.R.word (varWord 1)) :=
  (three_names hx hy hz).tag (by decide) (by decide) (by decide)

theorem mul (hx : x.isName) (hy : y.isName) (hz : z.isName) :
    Laws (mulW (FragBuss.positive (Nat.le_refl 1)) m.h.toGraphModel x y z) True (x ≠ m.R.word (varWord 1) ∧ y ≠ m.R.word (varWord 1) ∧
      z ≠ m.R.word (varWord 1)) :=
  (three_names hx hy hz).tag (by decide) (by decide) (by decide)

theorem neg (h : Laws a P Q) : Laws (negW (FragBuss.positive (Nat.le_refl 1)) m.h.toGraphModel a) P Q :=
  h.tag (by decide) (by decide) (by decide)

theorem imp (h : Laws a P Q) (j : Laws b R S) : Laws (impW (FragBuss.positive (Nat.le_refl 1)) m.h.toGraphModel a b) (P ∧ R) (Q ∧ S) :=
  (h.cat j).tag (by decide) (by decide) (by decide)

theorem iff (h : Laws a P Q) (j : Laws b R S) : Laws (iffW (FragBuss.positive (Nat.le_refl 1)) m.h.toGraphModel a b) (P ∧ R) (Q ∧ S) :=
  (h.cat j).tag (by decide) (by decide) (by decide)

theorem all (hx : x.isName) (h : Laws a P Q) :
    Laws (allW (FragBuss.positive (Nat.le_refl 1)) m.h.toGraphModel x a) False (x ≠ m.R.word (varWord 1) ∧ Q) := by
  have te := Ends.token (m := m) (by decide : Tok.all ≠ .tick)
  have tc := Closed.token (m := m) (by decide : Tok.all ≠ .bd)
  have hy := (name hx).cat h
  exact ⟨te.cat hy.ends, tc.cat hy.closed,iff_false_intro (Bounded.all _),
    (Absent.cat_iff te).trans ((and_iff_right (Absent.token (by decide))).trans hy.absent_iff)⟩

theorem bd (hx : x.isName) (hy : y.isName) (h : Laws a P Q) :
    Laws (bdW (FragBuss.positive (Nat.le_refl 1)) m.h.toGraphModel x y a) (x ≠ y ∧ P)
      (x ≠ m.R.word (varWord 1) ∧ y ≠ m.R.word (varWord 1) ∧ Q) := by
  change Laws (m.R.word [.bd] ⋄ (x ⋄ y) ⋄ a) _ _
  rw [assoc]
  have te := Ends.token (m := m) (by decide : Tok.bd ≠ .tick)
  have ht := (name hx).cat ((name hy).cat h)
  exact ⟨te.cat ht.ends, Closed.bd hx hy h.closed,
    (Bounded.bd_iff hx hy).trans (and_congr_right fun _ => h.bound_iff),
    (Absent.cat_iff te).trans ((and_iff_right (Absent.token (by decide))).trans ht.absent_iff)⟩

theorem default (m : Model) :
    Laws (m.R.word (word (Form.eq 0 0))) True True := by
  have hn := FragWord.Word.var_name m.ind m.R 0
  have he : m.R.word (word (Form.eq 0 0)) =
      eqW (FragBuss.positive (Nat.le_refl 1)) m.h.toGraphModel (m.R.word (varWord 0)) (m.R.word (varWord 0)) := by
    rw [show word (Form.eq 0 0) = [Tok.eq] ++ (varWord 0 ++ varWord 0) from rfl,
      FragWord.word_append m.R m.ind,FragWord.word_append m.R m.ind]
    rfl
  have nh : m.R.word (varWord 0) ≠ m.R.word (varWord 1) :=
    fun h => (by decide : varWord 0 ≠ varWord 1) (m.R.word_inj h)
  rw [he]
  simpa only [Ne,nh,not_false_eq_true,and_self] using eq hn hn

end Laws
end SIT.FragMatrixScan
