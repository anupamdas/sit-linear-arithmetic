import SIT.FragMSPPlain

/-!
# Totality and uniqueness without MSP

In any old positive model two plain Σᵇ₁ inductions suffice. The first
constructs a length boundary only for shifts below the input length.
The second finds the quotient interval, with quotient bounded by x.
-/
namespace SIT.FragBuss.Ops
open Semantics
variable {D : Type} {R : Ops D} {i : Nat} {x y q : D}

theorem Shift.bound (d : R.Discrete) (h : R.Shift x y q) : R.le q x := by
  rcases h with ⟨_,rfl⟩|⟨u,_,_,_,hu,_⟩
  · exact d.least _
  have le := d.mul_mono q (d.one_le (d.succ_ne_zero u))
  rw [d.mul_comm _ q,d.mul_one,d.mul_comm _ q] at le
  exact d.trans le hu

namespace PlainModel
variable (H : R.PlainModel i) (hi : 1 ≤ i)

private def boundaryTest : Formula :=
  .imp (.neg (.le (.len (.var 1)) (.var 0)))
    (.bex 2 (.var 1) (.neg (.imp (.le (.succ (.var 2)) (.var 1))
      (.imp (.eq (.len (.var 2)) (.var 0))
        (.neg (.eq (.len (.succ (.var 2))) (.succ (.var 0))))))))

include H hi in
theorem boundary (x y : D) (lt : ¬ R.le (R.len x) y) :
    ∃ u, R.le u x ∧ R.le (R.succ u) x ∧ R.len u = y ∧
      R.len (R.succ u) = R.succ y := by
  let d := H.discrete
  let P (j : D) := ¬ R.le (R.len x) j →
    ∃ u, R.le u x ∧ R.le (R.succ u) x ∧ R.len u = j ∧ R.len (R.succ u) = R.succ j
  refine H.induct hi boundaryTest (by decide) (by decide) (fun _ => x) P ?_ ?_ ?_ y lt
  · intro j
    simp [boundaryTest,sat,eval,Semantics.set,P,Classical.not_imp]
  · intro pos
    have nz : x ≠ R.zero := fun e => pos (by rw [e,H.len_zero]; exact d.refl _)
    exact ⟨_,d.least _,by rw [d.succ_zero]; exact d.one_le nz,H.len_zero,
      by rw [d.succ_zero,H.len_one]⟩
  · intro j prev next
    obtain ⟨u,_,_,l,r⟩ := prev (fun e => next (d.trans e
      ((d.le_iff _ _).mpr ⟨R.one,rfl⟩)))
    let z := R.succ (R.add u u)
    have a : R.len z = R.succ j := (H.len_odd _).trans (congrArg R.succ l)
    have b : ¬ R.le x z := fun e => next (a ▸ H.len_mono e)
    refine ⟨z,(d.total _ _).resolve_right b,d.discrete b,a,?_⟩
    have c : R.succ z = R.add (R.succ u) (R.succ u) := by
      unfold z Functional.Ops.succ
      rw [← d.add_assoc (R.add u R.one),d.add_assoc u R.one u,
        d.add_comm R.one u,← d.add_assoc]
    rw [c,H.len_even _ (d.succ_ne_zero _),r]

private def quotientTest : Formula :=
  .bex 2 (.var 0) (.neg (.imp (.le (.mul (.var 2) (.var 1)) (.var 0))
    (.le (.mul (.succ (.var 2)) (.var 1)) (.var 0))))

include H hi in
theorem quotient (x p : D) (np : p ≠ R.zero) :
    ∃ q, R.le q x ∧ R.le (R.mul q p) x ∧ ¬ R.le (R.mul (R.succ q) p) x := by
  let d := H.discrete
  let P (z : D) := ∃ q, R.le q z ∧ R.le (R.mul q p) z ∧ ¬ R.le (R.mul (R.succ q) p) z
  refine H.induct hi quotientTest (by decide) (by decide) (fun _ => p) P ?_ ?_ ?_ x
  · intro j
    simp [quotientTest,sat,eval,Semantics.set,P,Classical.not_imp]
  · refine ⟨_,d.refl _,?_,?_⟩
    · rw [d.mul_comm,d.mul_zero]; exact d.refl _
    · rw [d.succ_zero,d.mul_comm,d.mul_one]
      exact fun e => np (d.antisymm e (d.least _))
  · rintro z ⟨q,b,lo,up⟩
    have adj : R.le z (R.succ z) := (d.le_iff _ _).mpr ⟨R.one,rfl⟩
    by_cases e : R.le (R.mul (R.succ q) p) (R.succ z)
    · refine ⟨_,(d.add_le _ _ R.one).mp b,e,?_⟩
      intro h
      have t := d.mul_reflect np (d.trans h (d.discrete up))
      exact d.succ_gt _ t
    · exact ⟨_,d.trans b adj,d.trans lo adj,e⟩

include H hi in
theorem total (x y : D) : ∃ q, R.Shift x y q := by
  by_cases lt : R.le (R.len x) y
  · exact ⟨_,Or.inl ⟨⟨_,rfl,lt⟩,rfl⟩⟩
  obtain ⟨u,_,l,h,k⟩ := H.boundary hi x y lt
  obtain ⟨q,_,b,c⟩ := H.quotient hi x (R.succ u) (H.discrete.succ_ne_zero _)
  exact ⟨q,Or.inr ⟨u,l,h,k,b,c⟩⟩

include H in
theorem unique {r : D} (h : R.Shift x y q) (g : R.Shift x y r) : q = r := by
  let d := H.discrete
  have exclusive {z a b : D} (ha : R.le (R.len a) b) (hz : R.le z a)
      (hb : R.len z = R.succ b) : False :=
    d.succ_gt _ (d.trans (show R.le (R.succ b) (R.len a) from hb ▸ H.len_mono hz) ha)
  have cmp {a b p : D} (le : R.le (R.mul a p) x)
      (lt : ¬ R.le (R.mul (R.succ b) p) x) : R.le a b :=
    Classical.byContradiction fun e => lt (d.trans (d.mul_mono _ (d.discrete e)) le)
  rcases h with ⟨⟨_,rfl,lg⟩,rfl⟩|⟨u,su,a,b,l,k⟩ <;>
    rcases g with ⟨⟨n,hn,lg'⟩,rfl⟩|⟨v,sv,c,e,t,f⟩
  · rfl
  · exact (exclusive lg sv e).elim
  · exact (exclusive (hn ▸ lg') su b).elim
  · have eq : u = v := d.antisymm
      (Classical.byContradiction fun z => exclusive (show R.le (R.len u) y by rw [a]; exact d.refl _) (d.discrete z) e)
      (Classical.byContradiction fun z => exclusive (show R.le (R.len v) y by rw [c]; exact d.refl _) (d.discrete z) b)
    subst v
    exact d.antisymm (cmp l f) (cmp t k)

include H hi in
theorem chooseMSP : ∃ f, (R.withMSP f).Basic := by
  let f := fun x y => Classical.choose (H.total hi x y)
  exact ⟨f,H.discrete,fun x y q =>
    ⟨fun h => H.unique (Classical.choose_spec (H.total hi x y)) h,
     fun e => e ▸ Classical.choose_spec (H.total hi x y)⟩,
    H.half_iff,H.len_zero,H.len_one,H.len_even,H.len_odd,H.len_mono⟩

end PlainModel
end SIT.FragBuss.Ops
