import SIT.SharpShift

/-! # The value of an accepted count is independent of the certificate -/
namespace SIT.Sharp.Census
open FragBuss
variable {m : World} {F : Kind} {x n z : m.D}
variable (h : Test F)
include h

theorem Test.law (x : m.D) (hn : m.O.le n (m.O.len z)) :
    ∃ C, Hosted m.O C ∧ PrefixLaw m.O n (F m x) C ∧ C n (count (m:=m) F x n) := by
  obtain ⟨a,b,_,r,_,t,_,w,_,l,c⟩ := h.chosen x hn
  exact ⟨_,h.hosted x a b r t w,l,c⟩

theorem Test.eq_at {C : m.D → m.D → Prop} {P : m.D → Prop} {k a : m.D}
    (hn : m.O.le n (m.O.len z)) (le : m.O.le n k)
    (d : Hosted m.O C) (l : PrefixLaw m.O k P C) (v : C n a)
    (eq : ∀ i, ¬m.O.le n i → (P i ↔ F m x i)) :
    a = count (m:=m) F x n := by
  obtain ⟨B,hb,lb,fb⟩ := h.law x hn
  have e (i) : m.O.add m.O.zero i = i := by
    rw [m.h.discrete.add_comm,m.h.discrete.add_zero]
  have u := shift m.h d hb l lb l.zero (by rwa [e]) hn
    (by intro i hi; rw [e]; exact eq i hi)
    (a := a) (by rwa [e]) fb
  rwa [e] at u

theorem Test.report_iff {c : m.D} (hn : m.O.le n (m.O.len z)) (nz : m.O.len z ≠ m.O.zero) :
    Reports m F x n z c ↔ c = count (m:=m) F x n := by
  have only {d : m.D} (p : Reports m F x n z d) : d = count (m:=m) F x n := by
    obtain ⟨b,_,r,_,t,_,w,_,l,v⟩ := p
    exact h.eq_at hn (m.h.discrete.refl _) (h.hosted x z b r t w) l v (fun _ _ => Iff.rfl)
  refine ⟨only,fun eq => ?_⟩
  obtain ⟨d,p⟩ := h.total x hn nz
  rwa [eq,← only p]

theorem Test.zero {raw : m.D} (hn : m.O.le n (m.O.len z))
    (none : ∀ i, ¬m.O.le n i → ¬F m raw i) :
    count (m:=m) F raw n = m.O.zero :=
  (h.eq_at hn (m.h.discrete.refl _) (emptyHosted m.O) (PrefixLaw.empty m.h none)
    rfl (fun _ _ => Iff.rfl)).symm

theorem Test.one (raw : m.D) [Decidable (F m raw m.O.zero)] :
    count (m:=m) F raw m.O.one = if F m raw m.O.zero then m.O.one else m.O.zero := by
  have hn : m.O.le m.O.one (m.O.len m.O.one) := by
    rw [m.h.len_one]
    exact m.h.discrete.refl _
  obtain ⟨_,_,l,e⟩ := h.law raw hn
  have lt := m.h.discrete.succ_gt m.O.zero
  have v := m.h.discrete.succ_zero
  rw [← v] at e l
  rcases l.step lt l.zero e with ⟨yes,t⟩ | ⟨no,t⟩
  · rw [if_pos yes,← v]; exact t
  · rw [if_neg no,← v]; exact t

theorem Test.add {a b c u v : m.D} (hn : m.O.le (m.O.add u v) (m.O.len z))
    (ha : ∀ i, ¬m.O.le u i → (F m c i ↔ F m a i))
    (hb : ∀ i, ¬m.O.le v i → (F m c (m.O.add u i) ↔ F m b i)) :
    count (m:=m) F c (m.O.add u v) =
      m.O.add (count (m:=m) F a u) (count (m:=m) F b v) := by
  have le := le_add m.h u v
  have small := m.h.discrete.trans (le_add m.h v u) (by rwa [m.h.discrete.add_comm v u] :
    m.O.le (m.O.add v u) (m.O.len z))
  obtain ⟨C,dC,lC,wC⟩ := h.law c hn
  obtain ⟨B,dB,lB,wB⟩ := h.law b small
  obtain ⟨k,hk⟩ := lC.total u le
  rw [← h.eq_at (m.h.discrete.trans le hn) le dC lC hk ha]
  exact shift m.h dC dB lC lB hk (m.h.discrete.refl _) small hb wC wB

end SIT.Sharp.Census
