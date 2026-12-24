import SIT.FragUBit

/-!
# One bounded formula for the two-level counting construction

Uniformity concerns the actual arithmetic definitions. The local proof
of the existence of each trace was given separately, using induction
at the first level. No nonstandard run is encoded by a Lean list.
-/
namespace SIT.FragU
open FragBuss FragTable Semantics FragCount
variable {Γ Δ : Ctx} {r : Proj Δ Γ} {C n t k a b : Fn Γ}

theorem Num.slot (hn : Num Γ n) (hk : Num Γ k) :
    Num Γ (fun m x => FragCount.slot m.h (n m x) (k m x)) := hk.rmul hn.len

theorem Num.fetch (ht : Num Γ t) (hC : Num Γ C) (hn : Num Γ n)
    (hk : Num Γ k) (ha : Num Γ a) :
    Pred Γ (fun m x => Fetch m.h (C m x) (n m x) (t m x) (k m x) (a m x)) := by
  refine Pred.congr (P := fun m x =>
    ∃ p, m.O.le p (FragCount.cap m.O (n m x)) ∧ m.h.lenOps.Jump (m.O.len (n m x)) p ∧
    ∃ z, m.O.le z (FragCount.cap m.O (C m x)) ∧ m.h.lenOps.Jump (FragCount.slot m.h (n m x) (k m x)) z ∧
    ∃ q, m.O.le q (t m x) ∧ ∃ r, m.O.le r (t m x) ∧
      m.R.addFn (m.R.mulFn (m.R.addFn (m.R.mulFn q p) (a m x)) z) r = t m x ∧
      m.R.LT r z ∧ m.R.LT (a m x) p) ?_ ?_
  · apply hn.twice.bind
    intro Δ r e p hp
    apply ((hn.len.lift e).jump hp).and
    apply (hC.twice.lift e).bind
    intro Θ s f z hz
    apply (((hn.slot hk).lift (e.comp f)).jump hz).and
    apply (ht.lift (e.comp f)).bind
    intro Λ u g q hq
    apply (ht.lift ((e.comp f).comp g)).bind
    intro Ω v w d hd
    have ed := (e.comp f).comp (g.comp w)
    have pp := hp.lift (f.comp (g.comp w))
    have zz := hz.lift (g.comp w)
    have qa := ((hq.lift w).rmul pp).radd (ha.lift ed)
    exact (((qa.rmul zz).radd hd).eq (ht.lift ed)).and
      ((hd.lt zz).and ((ha.lift ed).lt pp))
  intro m x
  constructor
  · rintro ⟨p,_,hp,z,l,hz,q,_,r,_,g⟩
    exact ⟨p,hp,z,l,hz,q,r,g⟩
  · rintro ⟨p,hp,z,l,hz,q,r,e,g⟩
    obtain ⟨_,lp,hp',_⟩ := m.h.bit_power (x := n m x) (m.R.refl _)
    obtain rfl := hp.unique hp'
    refine ⟨p,lp,hp,z,l,hz,q,?_,r,?_,e,g⟩ <;> rw [← e]
    · exact m.R.trans (m.R.le_mul_of_pos_right _ ((m.R.pos_iff _).mpr hp.ne_zero))
        (m.R.trans (m.R.le_add_right _ _) (m.R.trans
          (m.R.le_mul_of_pos_right _ ((m.R.pos_iff _).mpr hz.ne_zero))
          (m.R.le_add_right _ _)))
    · exact m.R.le_add_left _ _

def StepPred (Γ : Ctx) (S : ∀ m : Model, Γ.X m → Rule m.D) :=
  ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {k a b : Fn Δ},
    Num Δ k → Num Δ a → Num Δ b →
      Pred Δ (fun m x => S m (r m x) (k m x) (a m x) (b m x))

variable {S : ∀ m : Model, Γ.X m → Rule m.D}

theorem Num.rows (hC : Num Γ C) (hn : Num Γ n) (ha : Num Γ a) (hd : Num Γ k)
    (hb : Num Γ b) (hS : StepPred Γ S) :
    Pred Γ (fun m x => Rows m.h (C m x) (n m x) (S m x) (a m x) (k m x) (b m x)) := by
  unfold Rows
  apply (hd.le hC.len).and
  apply hC.twice.bind
  intro Δ r e t ht
  have hD := hd.lift e
  have hN := hn.lift e
  have hc := hC.lift e
  apply (ht.len.le (hN.slot hD.succ)).and
  apply (ht.fetch hc hN (Num.zero _) (ha.lift e)).and
  apply (ht.fetch hc hN hD (hb.lift e)).and
  apply hc.len.each
  intro Θ s f j hj
  apply ((hD.lift f).le hj).neg.imp
  apply (hN.lift f).bind
  intro Λ q g u hu
  apply (hN.lift (f.comp g)).bind
  intro Ω d l v hv
  have w := f.comp (g.comp l)
  have k' := hj.lift (g.comp l)
  have first := (ht.lift w).fetch (hc.lift w) (hN.lift w) k' (hu.lift l)
  have second := (ht.lift w).fetch (hc.lift w) (hN.lift w) k'.succ hv
  exact first.and (second.and (hS (e.comp w) k' (hu.lift l) hv))

def TestPred (Γ : Ctx) (P : ∀ m : Model, Γ.X m → m.D → Prop) :=
  ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {v : Fn Δ}, Num Δ v →
    Pred Δ (fun m y => P m (r m y) (v m y))

variable {P : ∀ m : Model, Γ.X m → m.D → Prop} {q d : Fn Γ}

theorem TestPred.lift (hp : TestPred Γ P) (e : Ext Δ Γ r) :
    TestPred Δ (fun m x => P m (r m x)) := fun f => hp (e.comp f)

theorem Num.localStep (ht : Num Γ t) (hq : Num Γ q) (hp : TestPred Γ P) :
    StepPred Γ (fun m x => FragCount.Local m.h (t m x) (P m x) (q m x)) := by
  intro Δ r e k a b hk ha hb
  have h := hp e (((ht.len.slot hq).lift e).radd hk)
  refine ((h.and (ha.succ.eq hb)).or (h.neg.and (ha.eq hb))).congr ?_
  intro m x
  by_cases p : P m (r m x) (m.R.addFn
      (FragCount.slot m.h (m.O.len (t m (r m x))) (q m (r m x))) (k m x)) <;>
    simp [FragCount.Local,inc,p,-Ops.Models.add_eq]

theorem Num.blockStep (ht : Num Γ t) (hp : TestPred Γ P) :
    StepPred Γ (fun m x => FragCount.Block m.h (t m x) (P m x)) := by
  intro Δ r e q a b hq ha hb
  have u := ht.lift e
  exact u.cap.rows u.len ha u.len.len hb
    (S := fun m x => FragCount.Local m.h (t m (r m x)) (P m (r m x)) (q m x))
    (u.localStep hq (P := fun m x => P m (r m x)) (hp.lift e))

theorem Num.countTrace (ht : Num Γ t) (hd : Num Γ d) (hb : Num Γ b)
    (hp : TestPred Γ P) :
    Pred Γ (fun m x => Count m.h (t m x) (P m x) (d m x) (b m x)) := by
  unfold Count
  apply (hd.le ht.len).and
  apply (hb.le hd).and
  apply (ht.len.eq (Num.zero _)).or
  apply ht.len.bind
  intro Δ s e q hq
  apply (ht.len.lift e).bind
  intro Θ u f r hr
  have g := e.comp f
  have tu := ht.lift g
  have hq' := hq.lift f
  apply (((tu.len.slot hq').radd hr).eq (hd.lift g)).and
  apply (hr.lt tu.len.len).and
  apply tu.len.bind
  intro Λ v l a ha
  have t' := tu.lift l
  have q' := hq'.lift l
  let U (m : Model) (x : Λ.X m) := s m (u m (v m x))
  have p' : TestPred Λ (fun m x => P m (U m x)) := fun f => hp ((g.comp l).comp f)
  have tr := t'.cap.rows t'.len (Num.zero _) q' ha
    (S := fun m x => FragCount.Block m.h (t m (U m x)) (P m (U m x)))
    (t'.blockStep (P := fun m x => P m (U m x)) p')
  exact tr.and (t'.cap.rows t'.len ha (hr.lift l) (hb.lift (g.comp l))
    (S := fun m x => FragCount.Local m.h (t m (U m x)) (P m (U m x)) (q m (u m (v m x))))
    (t'.localStep q' (P := fun m x => P m (U m x)) p'))

theorem Num.count (ht : Num Γ t) (hd : Num Γ d) (hb : Num Γ b)
    (hp : TestPred Γ P) :
    Pred Γ (fun m x => value m.h (t m x) (P m x) (d m x) = b m x) := by
  have w := hd.bind (F := fun m x y => Count m.h (t m x) (P m x) (d m x) y)
    (fun {_ _} e {_} hy =>
      (ht.lift e).countTrace (hd.lift e) hy (hp.lift e))
  refine ((ht.countTrace hd hb hp).or (w.neg.and ((Num.zero _).eq hb))).congr ?_
  intro m x
  dsimp only
  by_cases u : ∃ y, Count m.h (t m x) (P m x) (d m x) y
  · obtain ⟨y,h⟩ := u
    have v : ∃ y, m.O.le y (d m x) ∧ Count m.h (t m x) (P m x) (d m x) y :=
      ⟨y,h.2.1,h⟩
    rw [h.value_eq m.h (Nat.le_refl 1)]
    exact ⟨fun z => h.unique (Nat.le_refl _) (z.resolve_right (fun g => g.1 v)),
      fun z => Or.inl (z ▸ h)⟩
  · rw [value,dif_neg u]
    exact ⟨fun z => (z.resolve_left (fun g => u ⟨_,g⟩)).2,
      fun z => Or.inr ⟨fun ⟨_,_,h⟩ => u ⟨_,h⟩,z⟩⟩

end SIT.FragU
