import SIT.OrdinaryChecker

/-!
# The literal polynomial witness bound in the functional language

The relational sentence uses a graph for the bound. Its functional
counterpart here has a single universal quantifier over proof codes
followed by a syntactically bounded matrix. The equivalence includes
assignments whose first argument is not a word code at all.
-/

namespace SIT.OrdinaryH.FunctionalBound
open Semantics Functional UniformB Inline
open Param (Model)
open Arithmetic (base)
open Words (code word)

/-- The uniformly correct bounded formula of the ordinary checker. -/
noncomputable def test := OrdinaryH.functional.choose
theorem test_bounded : test.bounded = true := OrdinaryH.functional.choose_spec.1

noncomputable def checks (A : Fm) : Formula :=
  bind 2 (num (code A)) test

def bound (d : Nat) : Term := powTerm (.add (.var 3) (num 2)) d

noncomputable def matrix (A : Fm) (d : Nat) : Formula :=
  .imp (checks A) (.bex 7 (bound d) (bind 3 (.var 7) (checks (theory.box A))))

theorem bound_omits (d : Nat) : (bound d).omits 7 = true := by
  induction d with
  | zero => rfl
  | succ d ih => exact (Bool.and_eq_true _ _).mpr ⟨ih,rfl⟩

theorem checks_bounded (A : Fm) : (checks A).bounded = true := by
  simp [checks,Inline.bind,Formula.bounded,num_omits,test_bounded]

theorem matrix_bounded (A : Fm) (d : Nat) : (matrix A d).bounded = true := by
  simp [matrix,Formula.bounded,checks_bounded,bound_omits,Inline.bind,Term.omits]

variable {D : Type} (R : Ops D) (hd : R.Discrete) (hi : R.Induction)

noncomputable def model : Model := by
  letI : Nonempty D := ⟨R.zero⟩
  exact ⟨D,R.graphs,ringOps hd.models,hi.graphs⟩

theorem sat_test (σ : Val D) :
    R.sat σ test ↔ Checks labels (model R hd hi) (σ 3) (σ 2) := by
  exact (OrdinaryH.functional.choose_spec.2 R hd hi σ).trans
    ((translate_sat _ _ _).trans (reads (model R hd hi) _))

theorem sat_checks (σ : Val D) (A : Fm) :
    let m := model R hd hi
    R.sat σ (checks A) ↔ ∃ p : m.R.Word, p.code = σ 3 ∧
      (m.R.stream m.ind).accept (labels m) p (m.R.word (word A)) := by
  let m := model R hd hi
  rw [checks,bind_sat R _ _ _ (num_omits _ _) _ hd.refl,num_eval R m.R,sat_test R hd hi,
    set_self,set_other (by decide : 3 ≠ 2)]
  constructor
  · rintro ⟨p,a,hp,ha,h⟩
    exact ⟨p,hp,RingOps.Word.code_inj m.ind (ha.trans (m.R.word_code _).symm) ▸ h⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨p,_,hp,m.R.word_code _,h⟩

theorem eval_bound (σ : Val D) (d : Nat) :
    let m := model R hd hi
    R.eval σ (bound d) = Scan.power m (m.R.addFn (σ 3) (m.R.emb 2)) d := by
  let m := model R hd hi
  have h1 : R.one = m.R.emb 1 := hd.succ_zero.symm.trans (num_eval R m.R 1 σ)
  have ha (a b : D) : R.add a b = m.R.addFn a b := ((m.R.add_iff a b _).mp rfl).symm
  rw [bound,pow_eval R m.R _ _ _ hi.graphs h1,Ops.eval,Ops.eval,num_eval R m.R,ha]
  rfl

include hd hi in
theorem sat_all (σ : Val D) (A : Fm) (d : Nat) :
    R.sat σ (.all 3 (matrix A d)) ↔ R.sat σ (translate (replaySentence checker A d)) := by
  let m := model R hd hi
  rw [translate_sat]
  refine Iff.trans ?_ (reads.sat_replay m σ A d).symm
  simp only [matrix,Ops.sat,bind_sat R _ 3 (.var 7) (by decide) _ hd.refl,Ops.eval,
    sat_checks R hd hi,eval_bound R hd hi,set_self,set_other (by decide : 3 ≠ 7)]
  constructor
  · intro h p hp
    obtain ⟨_,le,q,rfl,hq⟩ := h p.code ⟨p,rfl,hp⟩
    exact ⟨q,le,hq⟩
  · rintro h _ ⟨p,rfl,hp⟩
    obtain ⟨q,le,hq⟩ := h p hp
    exact ⟨_,le,q,rfl,hq⟩

theorem transfer (A : Fm) (d : Nat) (h : Provable base (replaySentence checker A d)) :
    ∀ {D : Type} (R : Ops D), R.Discrete → R.Induction → ∀ σ : Val D,
      R.sat σ (.all 3 (matrix A d)) := by
  intro D R hd hi σ
  rw [sat_all R hd hi,translate_sat]
  exact Str.sound hd.models hi.graphs h σ

end SIT.OrdinaryH.FunctionalBound
