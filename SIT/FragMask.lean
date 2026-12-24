import SIT.FragMaskBit

/-!
# Mask comprehension in positive smash-free fragments

The induction formula has one unsharply bounded witness (the current
mask) followed by a sharp scan through the input length. The predicates
at individual positions can themselves have two-sided level-one
definitions. In particular the induction does not require simultaneous
witnesses for all of these local tests.
-/
namespace SIT.FragMask
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {i : Nat} {Γ : Ctx D} {t : Fn Γ}
    {σ : Val D} {x : Γ.X} (h : R.Models i) (hi : 1 ≤ i)

/-- A mask through the first j positions. -/
def Prefix (t : D) (F : D → Prop) (j : D) : Prop :=
  R.le j (R.len t) →
    ∃ m, R.le m (R.succ (R.add t t)) ∧ R.le (R.len m) j ∧
      ∀ k, R.le k (R.len t) → ¬ R.le j k → (bit h m k ↔ F k)

variable {P : Γ.X → D → Prop}
include hi

theorem prefix_sig (ht : Num R Γ t)
    (hp : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Both R Δ (fun y => P (r y) (v y))) :
    Sig R Γ.push (fun y => Prefix h (t y.1) (P y.1) y.2) := by
  have hu := ht.lift Γ.ext
  have hj := Num.last R Γ
  unfold Prefix
  refine Sig.congr ((hj.le hu.len).no.or ((hu.add hu).succ.bind
    (F := fun y m => R.le (R.len m) y.2 ∧ ∀ k, R.le k (R.len (t y.1)) →
      ¬ R.le y.2 k → (bit h m k ↔ P y.1 k)) ?_)) ?_
  · intro Δ r e m hm
    apply (hm.len.le (hj.lift e)).yes.and
    refine ((hu.lift e).eachPos ?_).yes
    intro Θ s f k hk
    have g := e.comp f
    exact ((hj.lift g).le hk).neg.imp
      (((hm.lift f).bit hk h hi).iff (hp (Γ.ext.comp g) hk))
  · intro y
    by_cases a : R.le y.2 (R.len (t y.1)) <;> simp [a]

omit hi in
theorem prefix_zero (t : D) (F : D → Prop) : Prefix h t F R.zero := by
  have l (k : D) : R.le R.zero k := h.emb_zero ▸ h.ring.least k
  exact fun _ => ⟨R.zero,l _,by rw [h.len_zero]; exact h.ring.refl _,fun k _ n => (n (l k)).elim⟩

theorem prefix_step {t j : D} {F : D → Prop} (a : Prefix h t F j) :
    Prefix h t F (R.succ j) := by
  intro lj
  have sj : R.succ j = h.ring.addFn j (h.ring.emb 1) := by
    rw [h.add_eq,h.emb_one]; rfl
  have l : R.le j (R.succ j) := by rw [sj]; exact h.ring.le_add_right _ _
  obtain ⟨m,lm,sm,bm⟩ := a (h.ring.trans l lj)
  obtain ⟨p,_,hp,_⟩ := h.bit_power (h.ring.trans l lj)
  have hm := (hp.boundary _).mpr sm
  have lk {k : D} (a : ¬ R.le (R.succ j) k) (b : ¬ R.le j k → (bit h m k ↔ F k)) :
      k = j ∨ (h.ring.LT k j ∧ (bit h m k ↔ F k)) := by
    rw [sj] at a
    by_cases u : R.le j k
    · exact Or.inl (h.ring.antisymm ((h.ring.lt_succ_iff _ _).mp a) u)
    · exact Or.inr ⟨u,b u⟩
  by_cases f : F j
  · have hs := hp.double
    rw [← sj] at hs
    have b : h.ring.LT (h.ring.addFn m p) (h.ring.mulFn (h.ring.emb 2) p) := by
      rw [h.ring.two_mul,h.ring.add_lt]
      exact hm
    have bound := hs.upper lj
    rw [h.ring.two_mul t,h.add_eq,h.add_eq,h.emb_one] at bound
    refine ⟨_, h.ring.trans (h.ring.le_of_lt b) bound,(hs.boundary _).mp b,?_⟩
    intro k u v
    rcases lk v (bm k u) with rfl|⟨lt,prev⟩
    · exact ⟨fun _ => f,fun _ => bit_new h hp hm⟩
    · exact (bit_keep h hi hp lt m).trans prev
  · refine ⟨m,lm,h.ring.trans sm l,?_⟩
    intro k u v
    rcases lk v (bm k u) with rfl|⟨_,prev⟩
    · exact iff_of_false (bit_low h sm) f
    · exact prev

theorem prefix_induction (hx : Γ.sat σ x) (ht : Num R Γ t)
    (hp : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Both R Δ (fun y => P (r y) (v y))) :
    ∀ j, Prefix h (t x) (P x) j :=
  FragDef.induct h hi hx (F := fun y => Prefix h (t y) (P y)) (prefix_sig h hi ht hp)
    (prefix_zero h _ _) (fun _ => prefix_step h hi)

theorem comprehension (hx : Γ.sat σ x) (ht : Num R Γ t)
    (hp : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Both R Δ (fun y => P (r y) (v y)))
    {n : D} (hs : h.lenOps.Jump n (t x)) :
    ∃ m, ¬ R.le (t x) m ∧ ∀ k, ¬ R.le n k → (bit h m k ↔ P x k) := by
  have l : R.le n (R.len (t x)) := by
    rw [← h.len_eq,hs.2]; exact h.ring.le_add_right _ _
  obtain ⟨m,_,sm,bm⟩ := prefix_induction h hi hx ht hp n l
  exact ⟨m,(hs.boundary _).mpr sm,fun k u => bm k (h.ring.trans (h.ring.le_of_lt u) l) u⟩

theorem comprehension_length (hx : Γ.sat σ x) (ht : Num R Γ t)
    (hp : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Both R Δ (fun y => P (r y) (v y))) :
    ∃ m, R.le m (R.add (t x) (t x)) ∧ R.le (R.len m) (R.len (t x)) ∧
      ∀ k, ¬ R.le (R.len (t x)) k → (bit h m k ↔ P x k) := by
  obtain ⟨m,_,sm,bm⟩ := prefix_induction h hi hx ht hp _ (h.ring.refl _)
  obtain ⟨p,lp,hp',_⟩ := h.bit_power (x := t x) (h.ring.refl _)
  have b := h.ring.lt_of_lt_of_le ((hp'.boundary _).mpr sm) lp
  rw [Functional.Ops.succ,← h.emb_one,← h.add_eq] at b
  exact ⟨m,(h.ring.lt_succ_iff _ _).mp b,sm,fun k u => bm k (h.ring.le_of_lt u) u⟩

end SIT.FragMask
