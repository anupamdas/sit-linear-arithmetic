import Rank.Classification

/-!
# Every admissible support has a presentation for the obstruction theorem
-/

namespace Rank.Window
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {B H d : K} {p : K → Prop} (W : Window G H)

include W in
theorem negligible {x : K} (e : |x| ≤ 1) : Tiny H x :=
  ((Modest.base _).mono (e.trans G.nl)).tiny W.tiny

include W in
theorem tz : Tiny H 0 := W.negligible (by simp)

theorem term (h : ∀ B, Big G B → ∃ s : Finset K, ∀ x, p x →
    ∃ c ∈ s, ∃ u a z, A.dyadic.carrier u ∧ A.Z u ∧ |u| ≤ B ∧
    W.S.Charge B a ∧ Tiny H z ∧ x = a + u*c + z) : W.Classified p := by
  classical
  refine ⟨1,1,?_⟩
  intro B b
  obtain ⟨s,t⟩ := h B b
  let f := fun c : K => fun _ : ℕ => c
  refine ⟨(insert 0 s).image f,?_⟩
  intro x hx
  rw [Nat.cast_one,one_mul]
  rcases hx with hp|rfl
  · obtain ⟨c,hc,u,a,z,hy,hi,hu,ha,hz,e⟩ := t x hp
    refine ⟨f c,mem_image_of_mem _ (mem_insert_of_mem hc),fun _ => u,a,z,?_,ha,hz,?_⟩
    · rw [←W.ints] at hi
      exact fun _ _ => ⟨hy,hi,hu⟩
    simpa [f] using e
  · refine ⟨f 0,mem_image_of_mem _ (mem_insert_self ..),fun _ => 1,0,0,?_,
      W.S.uncharged W.base (zero_le_one.trans b.l),W.tz,by simp [f]⟩
    intro i _
    exact ⟨A.dy_one,W.ints.symm ▸ A.one,(abs_one (α := K)).trans_le b.l⟩

theorem integral (h : ∀ B, Big G B → ∀ x, p x →
    W.S.Charge B x ∨ Tiny H x) : W.Classified p := by
  apply W.term
  intro B b
  refine ⟨{0},?_⟩
  intro x hx
  rcases h B b x hx with a|a
  · exact ⟨0,mem_singleton_self _,1,x,0,A.dy_one,A.one,(abs_one (α := K)).trans_le b.l,
      a,W.tz,by ring⟩
  exact ⟨0,mem_singleton_self _,1,0,x,A.dy_one,A.one,(abs_one (α := K)).trans_le b.l,
    W.S.uncharged W.base (zero_le_one.trans b.l),a,by ring⟩

theorem point (a : K) : W.Classified (fun x => x = a) := by
  apply W.term
  intro B b
  refine ⟨{a},?_⟩
  intro x h
  subst x
  exact ⟨a,mem_singleton_self _,1,0,0,A.dy_one,A.one,(abs_one (α := K)).trans_le b.l,
    W.S.uncharged W.base (zero_le_one.trans b.l),W.tz,by ring⟩

theorem halves (hd : 0 ≤ d) (h : Modest G.n d) :
    W.Classified (fun x => ∃ j, A.Z j ∧ 0 ≤ j ∧ x = d/A.P j) := by
  apply W.term
  intro B b
  obtain ⟨s,_,t⟩ := b.halves hd h
  refine ⟨s,?_⟩
  intro x hx
  obtain ⟨c,hc,u,hv,hi,hu,err⟩ := t x hx
  exact ⟨c,hc,u,0,x-u*c,hv,hi,hu,W.S.uncharged W.base (zero_le_one.trans b.l),
    W.negligible err,by ring⟩

theorem little {c k : K} {m : ℕ} (h : Tiny H (G.L*c)) (b : |k| ≤ (m:K)*G.L) :
    Tiny H (k*c) := by
  intro n
  have g := h (n*m)
  rw [Nat.cast_mul,mul_assoc,abs_mul,abs_of_pos (by linarith [G.nl] : 0 < G.L),
    ← mul_assoc (m:K)] at g
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right b (abs_nonneg _)) (Nat.cast_nonneg n)) g

theorem allowed (h : G.Allowed p) : W.Classified p := by
  induction h with
  | band m => exact W.integral (fun _ _ x hx => Or.inr (Modest.tiny ⟨m,hx⟩ W.tiny))
  | point a => exact W.point a
  | lattice =>
    apply W.integral
    rintro B b _ ⟨k,hk,rfl⟩
    apply Or.inl
    apply W.S.single W.base W.line (W.ints.symm ▸ hk)
    rw [Spectrum.cost,W.top,if_pos rfl]
    exact zero_le_one.trans b.l
  | @lookup c hc m =>
    apply W.integral
    rintro B b _ ⟨k,hk,le,rfl⟩
    rcases W.keys c hc with h|h
    · apply Or.inl
      apply W.S.single W.base h (W.ints.symm ▸ hk)
      unfold Spectrum.cost
      split
      · exact zero_le_one.trans b.l
      exact le.trans (b.room m)
    exact Or.inr (little h le)
  | halves hd h => exact W.halves hd h
  | sum _ _ a b => exact a.sum b
  | union _ _ a b => exact a.union b
  | smaller _ h a => exact a.mono h

end Rank.Window
