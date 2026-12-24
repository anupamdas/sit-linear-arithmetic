import SIT.FragCheckRank
import SIT.FragTypedChild

/-! # The graph-fragment induction test on positive arithmetic models -/
namespace SIT.FragCheck.Fold
open FragDef FragTable FragScan FragMatrixScan Words FragRank
noncomputable section

def parser (m : Model) : Parser m where
  form := FragScan.Grammar.tallies.form m
  test := fun hw => FragScan.Grammar.tallies.form_def hw
  free := fun h g e => (h.prefix g e).1

variable {m : Model} {a : W m} {r : Ranks}

theorem printed (m : Model) (A : Fm) : (parser m).form (m.R.word (word A)) :=
  FragScan.Grammar.tallies.form_word A

def sign (b : Bool) (r : Ranks) := if b then r.pos else r.neg

theorem quantified_iff (h : ∀ i b, holds (parser m) i b a ↔ sign b r ≤ i)
    (i : Nat) (b : Bool) : quantified (parser m) i b a ↔ sign b r.univ ≤ i := by
  cases b <;> cases i <;> simp [quantified,prior,sign,Ranks.univ,h] <;> omega

theorem holds_standard (m : Model) (A : Fm) (i : Nat) (b : Bool) :
    holds (parser m) i b (m.R.word (word A)) ↔ sign b (ranks A) ≤ i := by
  have h := printed m A
  have f := printed m
  have g := FragWord.Word.var_name m.ind m.R
  induction A generalizing i b with
  | hole e => cases e
  | atom t =>
    exact iff_of_true (atom t h i b) (by simp [sign,ranks,Ranks.atom])
  | neg A ih =>
    rw [word,cons_eq] at h ⊢
    refine (neg h (f A) i b).trans ((ih i (!b) (f A)).trans ?_)
    cases b <;> rfl
  | imp A B ih jh =>
    rw [word,cons_eq,append_eq] at h ⊢
    refine (imp h (f A) (f B) i b).trans ((and_congr (ih i (!b) (f A)) (jh i b (f B))).trans ?_)
    cases b <;> simp [sign,ranks,Ranks.arrow,Ranks.join,Ranks.flip,Nat.max_le]
  | iff A B ih jh =>
    rw [word,cons_eq,append_eq] at h ⊢
    refine (iff h (f A) (f B) i b).trans ((and_congr (ih i false (f A))
      (and_congr (jh i true (f B)) (and_congr (jh i false (f B)) (ih i true (f A))))).trans ?_)
    cases b <;> simp [sign,ranks,Ranks.equiv,Ranks.arrow,Ranks.join,Ranks.flip] <;> omega
  | all x A ih =>
    rw [word,cons_eq,append_eq] at h ⊢
    exact (all h (g x) (f A) i b).trans (quantified_iff (fun i b => ih i b (f A)) i b)
  | bd x y A ih =>
    rw [word,cons_eq,append_eq,append_eq,assoc] at h ⊢
    exact (bd h (g x) (g y) (f A) i b).trans (quantified_iff (fun i b => ih i b (f A)) i b)

def matrix (m : Model) (i : Nat) (w : W m) :=
  (parser m).form w ∧ Bounded w ∧ Absent w ∧ holds (parser m) i true w

theorem matrix_def (m : Model) (i : Nat) : Delta m.h (matrix m i) := by
  intro Γ a ha
  exact ((parser m).test ha).and (ha.bounded.and (ha.absent.and (holds_def (parser m) i true ha)))

theorem matrix_standard (m : Model) (i : Nat) (A : Fm) :
    matrix m i (m.R.word (word A)) ↔ test i A = true ∧ A.WF ∧ 1 ∉ A.vars := by
  have r := Reads.formula m A
  rw [matrix,and_iff_right (printed m A),r.bounded,r.absent,holds_standard,test_iff]
  exact ⟨fun ⟨h,f,g⟩ => ⟨⟨h,g⟩,Form.bounded_wf h,f⟩,fun ⟨⟨h,g⟩,_,f⟩ => ⟨h,f,g⟩⟩

theorem matrix_anchor {i : Nat} {w : m.R.Word} {n : Nat} (hw : w.code = m.R.emb n) :
    matrix m i w ↔ FragCheck.Num.MatrixCode (FragRank.test i) n := by
  constructor
  · intro h
    obtain ⟨A,rfl⟩ := FragScan.Grammar.Tallies.form_decode (T := FragScan.Grammar.tallies) hw h.1
    exact ⟨A,m.R.inj ((m.R.word_code _).symm.trans hw),(matrix_standard m i A).mp h⟩
  · rintro ⟨A,rfl,h⟩
    have e := FragWord.Word.code_inj m.ind (hw.trans (m.R.word_code (word A)).symm)
    rw [e]
    exact (matrix_standard m i A).mpr h

end
end SIT.FragCheck.Fold
