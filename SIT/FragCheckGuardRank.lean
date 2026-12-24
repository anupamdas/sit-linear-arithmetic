import SIT.FragCheckGuardLaws

/-! # Agreement of the guarded rank scan with the executable hierarchy -/
namespace SIT.FragCheck.Guarded
open FragDef FragTable FragScan FragMatrixScan Words FragRank FragPresentation
open Fold (printed sign parser)
noncomputable section

def passes (i : Nat) (b : Bool) (o : Option Ranks) :=
  ∃ r : Ranks, o = some r ∧ sign b r ≤ i

theorem flip_pass (i : Nat) (b : Bool) (o : Option Ranks) :
    passes i (!b) o ↔ passes i b (o.map Ranks.flip) := by
  cases o <;> cases b <;> simp [passes,sign,Ranks.flip]

theorem arrow_pass (i : Nat) (b : Bool) (p q : Option Ranks) :
    passes i (!b) p ∧ passes i b q ↔ passes i b (rank.returnArrow p q) := by
  cases p <;> cases q <;> cases b <;>
    simp [passes,sign,rank.returnArrow,Ranks.arrow,Ranks.join,Ranks.flip,Nat.max_le]

theorem iff_pass (i : Nat) (b : Bool) (p q : Option Ranks) :
    passes i false p ∧ passes i true q ∧ passes i false q ∧ passes i true p ↔
      passes i b (rank.returnIff p q) := by
  cases p <;> cases q <;> cases b <;>
    simp [passes,sign,rank.returnIff,Ranks.equiv,Ranks.arrow,Ranks.join,Ranks.flip] <;> omega

theorem quantified_iff {m : Model} {L : Fm} {a : m.R.Word} {o : Option Ranks}
    (h : ∀ i b, holds m L i b a ↔ passes i b o) (i : Nat) (b : Bool) :
    quantified m L i b a ↔ passes i b (o.map Ranks.univ) := by
  cases b <;> cases i <;> cases o <;> simp [quantified,prior,h,passes,sign,Ranks.univ] <;> omega

theorem bad_head {A : Fm} (h : ∀ g a : Fm, A = g.imp a → False) :
    ∃ t u, t ≠ Tok.imp ∧ word A = t :: u := by
  cases A with
  | atom a => cases a <;> exact ⟨_,_,by decide,rfl⟩
  | hole x _ => cases x
  | imp a b => exact (h _ _ rfl).elim
  | _ => exact ⟨_,_,by decide,rfl⟩

theorem holds_standard (m : Model) (L : Fm) (A : Fm) (i : Nat) (b : Bool) (hw : A.WF) :
    holds m L i b (m.R.word (word A)) ↔ passes i b (rank L A) := by
  have f := printed m
  have g := FragWord.Word.var_name m.ind m.R
  induction A using rank.induct L generalizing i b with
  | case1 t =>
    exact iff_of_true (atom t (f (.atom t)) L i b) (by simp [passes,rank,sign,Ranks.atom])
  | case2 A ih =>
    have h := f (.neg A)
    rw [word,cons_eq] at h ⊢
    exact (neg h (f A) L i b).trans ((ih _ _ hw).trans (flip_pass ..))
  | case3 A B ih jh =>
    have h := f (.imp A B)
    rw [word,cons_eq,append_eq] at h ⊢
    rw [Form.WF] at hw
    exact (imp h (f A) (f B) L i b).trans
      ((and_congr (ih _ _ hw.1) (jh _ _ hw.2)).trans (arrow_pass ..))
  | case4 A B ih jh =>
    have h := f (.iff A B)
    rw [word,cons_eq,append_eq] at h ⊢
    rw [Form.WF] at hw
    exact (iff h (f A) (f B) L i b).trans ((and_congr (ih _ _ hw.1)
      (and_congr (jh _ _ hw.2) (and_congr (jh _ _ hw.2) (ih _ _ hw.1)))).trans (iff_pass ..))
  | case5 y A => simp [Form.WF] at hw
  | case6 x y A ne ih =>
    have h := f (.bd x y A)
    rw [word,cons_eq,append_eq,append_eq,assoc] at h ⊢
    rw [rank,if_neg ne]
    rw [Form.WF] at hw
    exact (bd h (g x) (g y) (f A) L i b).trans (quantified_iff (fun i b => ih i b hw.2) i b)
  | case7 x G A ok ih =>
    have h := f (.all x (.imp G A))
    rw [word,cons_eq,append_eq,word,cons_eq m .imp,append_eq] at h ⊢
    rw [rank,if_pos ok,bind h (g x) (f G) (f A),guard_standard,and_iff_right ok]
    rw [Form.WF,Form.WF] at hw
    exact ih i b hw.2
  | case8 x G A bad =>
    have h := f (.all x (.imp G A))
    rw [word,cons_eq,append_eq,word,cons_eq m .imp,append_eq] at h ⊢
    rw [rank,if_neg bad,bind h (g x) (f G) (f A),guard_standard]
    simp [bad,passes]
  | case9 x A h =>
    have t := f (.all x A)
    have no : rank L (.all x A) = none := by
      cases A with
      | imp G a => exact (h G a rfl).elim
      | _ => rfl
    obtain ⟨d,u,ne,e⟩ := bad_head h
    rw [word,cons_eq,append_eq,e,cons_eq m d u] at t ⊢
    exact iff_of_false (reject ne t (g x) _ _ _) (by simp [no,passes])

end
end SIT.FragCheck.Guarded
