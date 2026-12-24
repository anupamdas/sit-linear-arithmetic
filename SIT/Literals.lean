import SIT.Fixed
import SIT.Def
import SIT.Absoluteness

namespace SIT.Literals
open Semantics Graph Rep Fixed Arithmetic Form

/-- Variable 2 holds the formula code and variable 3 the proof code. -/
def input : Ctx where
  X := Nat × Nat
  names := [2,3]
  sat s σ x := σ 2 = s.emb x.1 ∧ σ 3 = s.emb x.2
  localize h e := ⟨(e 2 (by simp)).trans h.1,(e 3 (by simp)).trans h.2⟩

theorem formulaNumber : Num input Prod.fst := by
  intro i _
  refine ⟨Form.eq i 2,trivial,?_,?_⟩
  · intro j h
    simp [input] at h
    simp [Form.eq,Fresh,Atom.vars,h]
  · intro D M s σ x h
    change σ i = σ 2 ↔ _
    rw [h.1]

theorem proofNumber : Num input Prod.snd := by
  intro i _
  refine ⟨Form.eq i 3,trivial,?_,?_⟩
  · intro j h
    simp [input] at h
    simp [Form.eq,Fresh,Atom.vars,h]
  · intro D M s σ x h
    change σ i = σ 3 ↔ _
    rw [h.2]

def Correct (t : Test) :=
  ∀ {D : Type} {M : Str D} (s : Standard M) (σ : Semantics.Val D) (p a : Nat),
    σ 2 = s.emb a → σ 3 = s.emb p → (M.sat σ t.check ↔ Bound.Check base p a)

theorem from_pred (h : Pred input (fun x => Bound.Check base x.2 x.1)) :
    ∃ t : Test, Correct t := by
  obtain ⟨a,w,v,c⟩ := h
  refine ⟨⟨a,w,fun i h k => v i (by simp [input,h,k])⟩, ?_⟩
  exact fun s σ p a ha hp => c s σ (a,p) ⟨ha,hp⟩

theorem reflects {t : Test} (h : Correct t) : (withChecker t).Reflects := by
  intro p a
  apply Canon.complete
  · refine ⟨Numeral.wf _ _,Numeral.wf _ _,?_⟩
    split <;> exact t.wf
  intro D nd M hb _ σ
  let s := standard hb
  rw [Str.sat,s.num_iff,Str.sat,s.num_iff]
  intro ha hp
  have he := (h s σ p a ha hp).trans Checker.checkCode_iff.symm
  split
  · next ht => exact he.mpr ht
  · next ht => exact fun hyes => ht (he.mp hyes)

end SIT.Literals
