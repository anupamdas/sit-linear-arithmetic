import SIT.FragPos

/-!
# Letters at sharply bounded positions
A letter is exactly a word of radix scale 16. Positions are zero-based.
-/
namespace SIT.FragBuss.Ops.Models
open Semantics
variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i) (hi : 1 ≤ i)
local notation "S" => (FragWord.stream H.ring (H.ind.weak hi))
local infixr:70 " ⋄ " => Lines.Stream.cat (FragWord.stream H.ring (H.ind.weak hi))

theorem size_nil : H.size (RingOps.Word.empty H.ring) = H.ring.emb 0 := by
  apply H.size_of_jump
  rw [H.ring.zero_mul]
  exact H.lenOps.jump_zero

include hi

theorem size_empty : H.size (S).empty = H.ring.emb 0 := H.size_nil

theorem size_zero_iff (a : H.ring.Word) : H.size a = H.ring.emb 0 ↔ a = (S).empty := by
  rw [← H.size_empty hi,H.size_eq hi]
  exact (RingOps.Word.eq_empty _).symm

theorem size_one {a : H.ring.Word} (ha : a.scale = H.ring.emb 16) :
    H.size a = H.ring.emb 1 := by
  have h := H.lenOps.jump_zero.double.double.double.double
  simp only [H.ring.mul_emb,H.ring.add_emb] at h
  apply (H.size_jump hi a).four_unique
  rw [ha,H.ring.one_mul]
  exact h

def letterAt (T : H.ring.Word → Prop) (w : H.ring.Word) (j : D) :=
  ∃ u a v, w = (u ⋄ a) ⋄ v ∧ H.size u = j ∧ a.scale = H.ring.emb 16 ∧ T a

theorem at_lt {T : H.ring.Word → Prop} {w : H.ring.Word} {j : D}
    (h : H.letterAt hi T w j) : H.ring.LT j (H.size w) := by
  obtain ⟨u,a,v,rfl,rfl,ha,_⟩ := h
  rw [H.size_cat hi,H.size_cat hi,H.size_one hi ha]
  exact H.ring.lt_of_lt_of_le (H.ring.lt_succ _) (H.ring.le_add_right _ _)

theorem at_cat (T : H.ring.Word → Prop) (x y : H.ring.Word) (j : D) :
    H.letterAt hi T (x ⋄ y) j ↔ H.letterAt hi T x j ∨
      ∃ k, j = H.ring.addFn (H.size x) k ∧ H.letterAt hi T y k := by
  constructor
  · rintro ⟨u,a,v,eq,rfl,ha,p⟩
    by_cases le : R.le (H.size (u ⋄ a)) (H.size x)
    · obtain ⟨t,e,_⟩ := FragWord.Word.compare_le (H.ind.weak hi) eq.symm
        ((H.size_le hi _ _).mp le)
      exact Or.inl ⟨u,a,t,e,rfl,ha,p⟩
    have lt : H.ring.LT (H.size x) (H.size (u ⋄ a)) := le
    rw [H.size_cat hi,H.size_one hi ha,H.ring.lt_succ_iff] at lt
    rw [(S).assoc] at eq
    obtain ⟨t,rfl,e⟩ := FragWord.Word.compare_le (H.ind.weak hi) eq ((H.size_le hi _ _).mp lt)
    exact Or.inr ⟨_,H.size_cat hi _ _,t,a,v,e.trans ((S).assoc ..).symm,rfl,ha,p⟩
  · rintro (⟨u,a,v,rfl,rfl,ha,p⟩ | ⟨k,rfl,u,a,v,rfl,rfl,ha,p⟩)
    · exact ⟨u,a,_,(S).assoc ..,rfl,ha,p⟩
    · exact ⟨x ⋄ u,a,v,by simp only [(S).assoc],H.size_cat hi _ _,ha,p⟩

theorem at_single (T : H.ring.Word → Prop) (j : D) {a : H.ring.Word}
    (ha : a.scale = H.ring.emb 16) :
    H.letterAt hi T a j ↔ j = H.ring.emb 0 ∧ T a := by
  constructor
  · intro h
    have lt := H.at_lt hi h
    have e : j = H.ring.emb 0 := by
      rw [H.size_one hi ha,← H.ring.zero_add (H.ring.emb 1),H.ring.lt_succ_iff] at lt
      exact (H.ring.le_zero_iff _).mp lt
    obtain ⟨u,b,v,eq,eu,hb,p⟩ := h
    rw [(H.size_zero_iff hi u).mp (eu.trans e),(S).leftId] at eq
    obtain ⟨rfl,_⟩ := FragWord.Word.same_cut (H.ind.weak hi)
      (eq.symm.trans ((S).rightId _).symm) (hb.trans ha.symm)
    exact ⟨e,p⟩
  · rintro ⟨rfl,p⟩
    exact ⟨(S).empty,a,(S).empty,by rw [(S).leftId,(S).rightId],H.size_empty hi,ha,p⟩

end SIT.FragBuss.Ops.Models

namespace SIT.FragDef
open FragBuss
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {Γ : Ctx D}
  {w : WFn H Γ} {j : Fn Γ}

theorem WNum.oneDigit (hw : WNum H Γ w) :
    Both R Γ (fun x => (w x).scale = H.ring.emb 16) := hw.scale.eq (Num.emb H Γ _)

theorem WNum.letterAt (hw : WNum H Γ w) (hj : Num R Γ j) (hi : 1 ≤ i)
    {T : H.ring.Word → Prop}
    (hT : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn H Δ},
      WNum H Δ a → Both R Δ (fun x => T (a x))) :
    Both R Γ (fun x => H.letterAt hi T (w x) (j x)) := by
  apply hw.subword hi (G := fun x u a _ => H.size u = j x ∧ a.scale = H.ring.emb 16 ∧ T a)
  intro Δ r e u a v hu ha _
  exact (hu.size.eq (hj.lift e)).and (ha.oneDigit.and (hT e ha))

end SIT.FragDef
