import SIT.SharpFields

/-!
# Rectangular traces

Flatten a pair of times (i,j) to i·r+j, where 0 ≤ j < r. Existential
sharp indices in the flattened invariant avoid a division function.
The final state of one stage may be reinterpreted as the initial state
of the next without writing another field.
-/

namespace SIT.Sharp
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {Γ : Ctx D} {σ : Val D} {x : Γ.X}
  {a z t r i j p w d : D}
  {T : Γ.X → D → D → D → D → Prop} {P : Γ.X → D → D → D → Prop}

def QuadDef (R : Ops D) (Γ : Ctx D) (T : Γ.X → D → D → D → D → Prop) : Prop :=
  ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {i j w d : Fn Δ},
    Num R Δ i → Num R Δ j → Num R Δ w → Num R Δ d →
    Pred R Δ (fun y => T (s y) (i y) (j y) (w y) (d y))

def NestedPrior (R : Ops D) (z t r : D) (f : D → D → D → D → Prop) : Prop :=
  ∀ i j w v, ¬ R.le t i → ¬ R.le r j →
    (∀ b c, R.le b (R.add (R.mul i r) j) →
      (Row R z (R.mul t r) w b c ↔ Row R z (R.mul t r) v b c)) →
    ∀ d, f i j w d ↔ f i j v d

namespace Nested

def Inv (R : Ops D) (z r : D) (P : D → D → D → Prop) (p w : D) : Prop :=
  ∃ i, R.le i (R.len z) ∧ ∃ j, R.le j (R.len z) ∧ ¬ R.le r j ∧
    R.add (R.mul i r) j = p ∧ P i j w

def Tr (R : Ops D) (z r : D) (T : D → D → D → D → Prop) (p w d : D) : Prop :=
  ∃ i, R.le i (R.len z) ∧ ∃ j, R.le j (R.len z) ∧ ¬ R.le r j ∧
    R.add (R.mul i r) j = p ∧ T i j w d

theorem Inv.definable {u n : Fn Γ} (hz : Num R Γ u) (hr : Num R Γ n) (hP : TransDef R Γ P) :
    InvDef R Γ (fun y => Inv R (u y) (n y) (P y)) := by
  intro Δ s e p w hp hw
  unfold Inv
  apply (hz.lift e).sharpEx
  intro Θ a g i hi
  apply (hz.lift (e.comp g)).sharpEx
  intro Ψ b h j hj
  let l := g.comp h
  have nr := hr.lift (e.comp l)
  exact (nr.leS hj).neg.and (((((hi.lift h).mul nr).add hj).eqS (hp.lift l)).and
    (hP (e.comp l) (hi.lift h) hj (hw.lift l)))

theorem Tr.definable {u n : Fn Γ} (hz : Num R Γ u) (hr : Num R Γ n) (hT : QuadDef R Γ T) :
    TransDef R Γ (fun y => Tr R (u y) (n y) (T y)) := by
  intro Δ s e p w d hp hw hd
  unfold Tr
  apply (hz.lift e).sharpEx
  intro Θ a g i hi
  apply (hz.lift (e.comp g)).sharpEx
  intro Ψ b h j hj
  let l := g.comp h
  have nr := hr.lift (e.comp l)
  exact (nr.leS hj).neg.and (((((hi.lift h).mul nr).add hj).eqS (hp.lift l)).and
    (hT (e.comp l) (hi.lift h) hj (hw.lift l) (hd.lift l)))

section
variable (H : R.Models 0)
include H

theorem Inv.read {P : D → D → D → Prop} (h : Inv R z r P (R.add (R.mul i r) j) w)
    (lt : ¬ R.le r j) : P i j w := by
  obtain ⟨i',_,j',_,jlt,e,b⟩ := h
  obtain ⟨rfl,rfl⟩ := Packed.address H jlt lt e
  exact b

theorem Tr.read {T : D → D → D → D → Prop} (h : Tr R z r T (R.add (R.mul i r) j) w d)
    (lt : ¬ R.le r j) : T i j w d := by
  obtain ⟨i',_,j',_,jlt,e,b⟩ := h
  obtain ⟨rfl,rfl⟩ := Packed.address H jlt lt e
  exact b

theorem active (hp : ¬ R.le (R.mul t r) (R.add (R.mul i r) j)) : ¬ R.le t i :=
  fun le => hp (H.discrete.trans (H.discrete.mul_mono r le)
    ((H.discrete.le_iff _ _).mpr ⟨j,rfl⟩))

theorem Tr.prior {T : D → D → D → D → Prop} (safe : NestedPrior R z t r T) :
    Prior R z (R.mul t r) (Tr R z r T) := by
  intro p w v lt same d
  unfold Tr
  refine exists_congr fun i => and_congr_right fun _ =>
    exists_congr fun j => and_congr_right fun _ => and_congr_right fun hj =>
      and_congr_right fun eq => ?_
  subst p
  exact safe _ _ _ _ (active H lt) hj same d

theorem Inv.roll {P : D → D → D → Prop} (ht : R.le t (R.len z)) (hr : R.le r (R.len z))
    (nr : r ≠ R.zero) (roll : ∀ i w, ¬ R.le t i → P i r w → P (R.succ i) R.zero w)
    (lt : ¬ R.le t i) (lj : ¬ R.le r j) (h : P i (R.succ j) w) :
    Inv R z r P (R.succ (R.add (R.mul i r) j)) w := by
  let g := H.discrete
  unfold Functional.Ops.succ
  rw [g.add_assoc]
  by_cases next : R.le r (R.succ j)
  · have je := g.antisymm (g.discrete lj) next
    rw [je] at h
    refine ⟨_,g.trans (g.discrete lt) ht,_,g.least _,?_,?_,roll i w lt h⟩
    · exact fun bad => nr (g.antisymm bad (g.least _))
    · rw [g.add_zero, Packed.mul_succ H]
      exact congrArg (R.add _) je.symm
  · exact ⟨i,g.trans ((g.total _ _).resolve_right lt) ht,_,g.trans (g.discrete lj) hr,
      next,rfl,h⟩

end
end Nested

/-- Two nested loops, storing one bounded value at each inner step.
The slot (i,j) uses row i·r+j+1. The invariant at j counts the first
j completed writes of stage i. -/
theorem nestedTrace (H : R.Models 0) {z t r : Fn Γ} (hx : Γ.sat σ x)
    (hz : Num R Γ z) (ht : Num R Γ t) (hr : Num R Γ r)
    (hT : QuadDef R Γ T) (hP : TransDef R Γ P)
    (htMax : R.le (t x) (R.len (z x))) (hrMax : R.le (r x) (R.len (z x)))
    (max : R.le (R.mul (t x) (r x)) (R.len (z x)))
    (cap : R.le (R.mul (R.mul (t x) (r x)) (R.len (R.len (z x)))) (R.len a))
    (r_ne : r x ≠ R.zero)
    (safe : NestedPrior R (z x) (t x) (r x) (T x))
    (start : ∀ w, P x R.zero R.zero w)
    (roll : ∀ i w, ¬ R.le (t x) i → P x i (r x) w → P x (R.succ i) R.zero w)
    (step : ∀ i j w, ¬ R.le (t x) i → ¬ R.le (r x) j → P x i j w →
      ∃ d, R.le d (R.len (z x)) ∧ T x i j w d ∧
        (Row R (z x) (R.mul (t x) (r x)) w (R.succ (R.add (R.mul i (r x)) j)) d →
          P x i (R.succ j) w) ∧
        ∀ e, R.le e (R.len (z x)) → T x i j w e → e=d) :
    ∃ w, R.le (R.len w) (R.mul (R.mul (t x) (r x)) (R.len (R.len (z x)))) ∧
      (∀ i j, ¬ R.le (t x) i → R.le j (r x) → P x i j w) ∧ P x (t x) R.zero w ∧
      (∀ i j, ¬ R.le (t x) i → ¬ R.le (r x) j →
        ∃ d, Row R (z x) (R.mul (t x) (r x)) w (R.succ (R.add (R.mul i (r x)) j)) d ∧
          T x i j w d) := by
  let h := H.discrete
  have pos : ¬ R.le (r x) R.zero := fun bad => r_ne (h.antisymm bad (h.least _))
  have init : ∀ w, Nested.Inv R (z x) (r x) (P x) R.zero w := by
    intro w
    exact ⟨_,h.least _,_,h.least _,pos,by rw [h.add_zero,h.mul_comm,h.mul_zero],start w⟩
  obtain ⟨w,len,inv,done⟩ := seqTrace H
    (T := fun y => Nested.Tr R (z y) (r y) (T y))
    (P := fun y => Nested.Inv R (z y) (r y) (P y))
    hx hz (ht.mul hr) (Nested.Tr.definable hz hr hT) (Nested.Inv.definable hz hr hP) max cap (Nested.Tr.prior H safe) init (by
      rintro p w lp ⟨i,bi,j,bj,lj,eq,ih⟩
      subst p
      have li := Nested.active H lp
      obtain ⟨d,bd,tr,advance,un⟩ := step i j w li lj ih
      exact ⟨d,bd,⟨i,bi,j,bj,lj,rfl,tr⟩,
        fun rw => Nested.Inv.roll H htMax hrMax r_ne roll li lj (advance rw),
        fun e be he => un e be (Nested.Tr.read H he lj)⟩)
  have rd (i j : D) (li : ¬ R.le (t x) i) (lj : ¬ R.le (r x) j) :
      ∃ d, Row R (z x) (R.mul (t x) (r x)) w (R.succ (R.add (R.mul i (r x)) j)) d ∧
        T x i j w d := by
    obtain ⟨d,hrow,tr⟩ := done _ (Packed.before H lj li)
    exact ⟨d,hrow,tr.read H lj⟩
  have inner (i j : D) (li : ¬ R.le (t x) i) (lj : ¬ R.le (r x) j) :
      P x i j w :=
    Nested.Inv.read H (inv _ ((h.total _ _).resolve_right (Packed.before H lj li))) lj
  refine ⟨w,len,?_,?_,rd⟩
  · intro i j li bj
    by_cases last : R.le (r x) j
    · obtain ⟨k,hk⟩ := h.predecessor r_ne
      have lk : ¬ R.le (r x) k := fun le => h.succ_gt k (hk.symm ▸ le)
      obtain ⟨d,_,_,advance,un⟩ := step i k w li lk (inner i k li lk)
      obtain ⟨e,read,tr⟩ := rd i k li lk
      rw [un e (read.bound H) tr] at read
      rw [h.antisymm bj last,←hk]
      exact advance read
    · exact inner i j li last
  · have final := inv _ (h.refl _)
    rw [←h.add_zero (R.mul (t x) (r x))] at final
    exact final.read H pos

end SIT.Sharp
