import Bound.Unary
import SIT.HeaderDSL

/-! # The standard graph for the exact box code

Recover the arithmetic registers of the actual unary numeral from the
existing diagonal computation certificate. This does not presuppose that
the theory proves that the computation terminates.
-/
namespace SIT.Parikh.BoxGraph
open Header Words Form

def front : List Tok :=
  .all :: (varWord 2 ++ [.imp,.neg,.all] ++ varWord 0 ++ [.neg,.neg,.imp])

def back (u : Graph.Test) : List Tok :=
  .neg :: (word (Form.eq 0 2) ++ word (ex 3 u.check))

def boxed (u : Graph.Test) (n : ℕ) : Fm :=
  all 2 (imp (Numeral.num 2 n) (ex 3 u.check))

def join (s : Graph.Test) (u v : ℕ) := raw front + scale front * (u + v * pack (back s))

theorem printed (s : Graph.Test) (n : ℕ) :
    word (boxed s n) = front ++ (word (Numeral.core n) ++ back s) := by
  simp [boxed,word,Numeral.num,front,back,ex,conj,List.append_assoc]

theorem pack_join (a b : List Tok) : pack (a ++ b) = raw a + scale a * pack b := by
  have h : pack (a ++ b) + scale a = pack a + scale a * pack b := pack_append a b
  rw [← raw_add_scale a] at h
  omega

theorem code_join (s : Graph.Test) (n : ℕ) :
    code (boxed s n) = join s (r n) (t n) := by
  rw [code,printed,pack_join,pack_join]
  rfl

/-- Bounded test for a positive power of two, including 1. -/
def Binary (x : ℕ) :=
  1 ≤ x ∧ ∀ u ≤ x, ∀ v ≤ x, x = u * v → u = 1 ∨ ∃ w ≤ u, u = 2 * w

theorem binary_iff (x : ℕ) : Binary x ↔ ∃ k, x = 2^k := by
  constructor
  · intro h
    induction x using Nat.strongRecOn with
    | ind x ih =>
      have p := h.1
      rcases h.2 x (Nat.le_refl _) 1 p (Nat.mul_one _).symm with e | ⟨z,_,e⟩
      · exact ⟨0,e⟩
      have g : Binary z := by
        refine ⟨by omega,?_⟩
        intro u hu v hv q
        have m := h.2 u (by omega) (2*v) (by omega)
        rw [q,Nat.mul_left_comm 2 u v] at e
        exact m e
      obtain ⟨k,y⟩ := ih z (by omega) g
      exact ⟨k+1,by rw [e,y,Nat.pow_succ']⟩
  rintro ⟨k,rfl⟩
  refine ⟨Nat.two_pow_pos _,?_⟩
  intro u _ v _ e
  have h : Mark (2^1) ((2^1)^k) u := by
    refine ⟨⟨v,e⟩,u-1,?_⟩
    have r : u ≠ 0 := by
      intro q
      rw [q,Nat.zero_mul] at e
      exact Nat.ne_of_gt (Nat.two_pow_pos k) e
    simp only [Nat.pow_one,show 2-1=1 by decide,Nat.one_mul]
    omega
  obtain ⟨j,_,rfl⟩ := (mark_iff (by decide : 0 < 1)).mp h
  cases j with
  | zero => exact Or.inl rfl
  | succ j =>
    exact Or.inr ⟨2^j,Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j),
      Nat.pow_succ'⟩

theorem raw_lt (n : ℕ) : r n < t n := by
  let w := word (Numeral.core n)
  have e := (pack_bounds w).2
  rw [Nat.pow_succ,Nat.pow_mul] at e
  change pack w < scale w * 2 at e
  change raw w < scale w
  have s := raw_add_scale w
  omega

theorem shift_binary (n : ℕ) : Binary (t n) := by
  rw [binary_iff]
  exact ⟨4*(word (Numeral.core n)).length,(Nat.pow_mul 2 4 (word (Numeral.core n)).length).symm⟩

theorem ordered {k l x u c : ℕ} (h : k < l) (a : x < 2^k) (p : 0 < c) :
    x + 2^k*c < u + 2^l*c := by
  have e := Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [Nat.pow_succ',Nat.mul_assoc] at e
  have g : 2^k ≤ 2^k * c := Nat.le_mul_of_pos_right _ p
  omega

theorem register_unique {n u v : ℕ} (h : Binary v) (a : u < v)
    (e : F n u v = F n (r n) (t n)) : u = r n ∧ v = t n := by
  have c : 0 < fC + fD * n := Nat.lt_of_lt_of_le (by decide : 0 < fC) (Nat.le_add_right ..)
  have m := Nat.eq_of_mul_eq_mul_left (by decide : 0 < fB) (Nat.add_left_cancel e)
  obtain ⟨k,l⟩ := (binary_iff _).mp h
  obtain ⟨j,b⟩ := (binary_iff _).mp (shift_binary n)
  have d := raw_lt n
  rw [l,b] at m
  rw [l] at a
  rw [b] at d
  have z : k = j := by
    rcases Nat.lt_trichotomy k j with g | g | g
    · exact (Nat.ne_of_lt (ordered g a c) m).elim
    · exact g
    · exact (Nat.ne_of_lt (ordered g d c) m.symm).elim
  rw [z] at l m
  exact ⟨Nat.add_right_cancel m,l.trans b.symm⟩

theorem specification (s : Graph.Test) (a b : ℕ) :
    (∃ w z u v, Cert a z w ∧ Binary v ∧ u < v ∧ z = F a u v ∧ b = join s u v) ↔
      b = code (boxed s a) := by
  rw [code_join]
  constructor
  · rintro ⟨w,z,u,v,e,h,g,rfl,q⟩
    obtain ⟨rfl,rfl⟩ := register_unique h g (cert_sound e)
    exact q
  intro e
  obtain ⟨w,g⟩ := cert_exists a
  exact ⟨w,_,_,_,g,shift_binary a,raw_lt a,rfl,e⟩

end SIT.Parikh.BoxGraph
