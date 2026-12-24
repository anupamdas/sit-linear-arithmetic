import SIT.SharpPassDef
import SIT.SharpTallies

/-!
# The concrete ordinary proof predicate in all level-zero models

All components use the same packed word representation. The arity parser
uses the actual compressed letter counts. The guard test includes MSP.
The standard anchor is only used to identify codes of literal standard
proofs. The bounded definition and the constructor laws are uniform.
-/
namespace SIT.Sharp.Syntax
open Grammar Words MatrixScan FragLengthGraph
noncomputable section
variable (T : Tallies) (L : Fm) (m : World)

theorem pass_standard (A : Fm) : pass T L (m.R.word (word A)) ↔ levelZero L A = true := by
  have name := FragWord.Word.var_name m.ind m.R
  have formula := T.form_word (m := m)
  induction A using FragPresentation.rank.induct L with
  | case1 a => exact iff_of_true (pass_atom T L m a) rfl
  | case2 a ih =>
    rw [word,cons_eq,pass_neg (formula a),levelZero]
    exact ih
  | case3 a b ih jh =>
    rw [word,cons_eq,append_eq,pass_imp (formula a) (formula b),levelZero,Bool.and_eq_true]
    exact and_congr ih jh
  | case4 a b ih jh =>
    rw [word,cons_eq,append_eq,pass_equiv (formula a) (formula b),levelZero,Bool.and_eq_true]
    exact and_congr ih jh
  | case5 y a =>
    have t := formula (.bd y y a)
    rw [word,cons_eq] at t ⊢
    exact iff_of_false (reject_bd t) (by simp [levelZero])
  | case6 x y a _ _ =>
    have t := formula (.bd x y a)
    rw [word,cons_eq] at t ⊢
    exact iff_of_false (reject_bd t) (by simp [levelZero])
  | case7 x g a ok ih =>
    rw [word,cons_eq,append_eq,word,cons_eq m .imp,append_eq,
      pass_bind (name x) (formula g) (formula a),guard_standard,levelZero,Bool.and_eq_true]
    exact and_congr Iff.rfl ih
  | case8 x g a e =>
    rw [word,cons_eq,append_eq,word,cons_eq m .imp,append_eq,
      pass_bind (name x) (formula g) (formula a),guard_standard]
    simp [levelZero,e]
  | case9 x a h =>
    have t := formula a
    rw [word,cons_eq,append_eq]
    rw [pass_all (name x) t]
    cases a with
    | imp g a => exact (h g a rfl).elim
    | atom r =>
      cases r <;> rw [word,atomWord,cons_eq] <;>
        exact iff_of_false (by rintro ⟨_,_,e,_⟩; exact different (by decide) ⟨_,e⟩) (by simp [levelZero])
    | hole i => cases i
    | _ =>
      rw [word,cons_eq]
      exact iff_of_false (by rintro ⟨_,_,e,_⟩; exact different (by decide) ⟨_,e⟩) (by simp [levelZero])

theorem matrix_standard (A : Fm) :
    matrix T L m (m.R.word (word A)) ↔
      FragPresentation.admits L 0 A = true ∧ A.WF ∧ 1 ∉ A.vars := by
  rw [matrix,and_iff_right (T.form_word A),well_bounds_standard,
    (Reads.formula m A).absent,pass_standard,levelZero_admits]
  simp [and_comm,and_assoc,and_left_comm]

theorem matrix_anchor {x : m.R.Word} {n : Nat} (h : x.code = m.R.emb n) :
    matrix T L m x ↔ FragCheck.Num.MatrixCode (FragPresentation.admits L 0) n := by
  constructor
  · intro e
    obtain ⟨A,rfl⟩ := Tallies.form_decode h e.1
    exact ⟨A,m.R.inj ((m.R.word_code _).symm.trans h),(matrix_standard T L m A).mp e⟩
  · rintro ⟨A,rfl,e⟩
    rw [FragWord.Word.code_inj m.ind (h.trans (m.R.word_code (word A)).symm)]
    exact (matrix_standard T L m A).mpr e

def exam : Matcher.Exam := fun m =>
  ⟨tallies.form m,fun w => w.isName,matrix tallies lengthF m⟩

theorem correct (m : World) : Matcher.Correct (exam m) :=
  ⟨fun h => tallies.form_anchor h,fun h => FragWord.Word.name_anchor m.ind h,
    fun h => matrix_anchor tallies lengthF m h⟩

theorem defined : Matcher.Tests exam :=
  ⟨fun h => tallies.form_def h,fun h => h.isName,fun h => matrix_def tallies lengthF h⟩

def proof : Relation := ordinary (Matcher.labels exam)

theorem represents : Nonempty (Representation proof) := defined.representation

theorem standard : StandardCodes proof := ordinary.standard (Matcher.agrees exam correct)

theorem combine : Combine proof := ordinary.combine (Matcher.agrees exam correct)

end
end SIT.Sharp.Syntax
