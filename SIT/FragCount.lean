import SIT.FragCountBlocks

/-!
# Counting a two-sided predicate at sharply bounded positions

The predicate may have arbitrary parameters. The value is zero outside
the supplied length bound. On the interval it has a unique certificate
of the existence of a packed trace. Both truth values of a test on the
result can use a positive existential witness for the count.
-/
namespace SIT.FragCount
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i)
    {Γ : Ctx D} {P : Γ.X → D → Prop} {t q d b : Fn Γ}

theorem local_sig (ht : Num R Γ t) (hq : Num R Γ q) (hp : Test R Γ P) :
    StepSig R Γ (fun x => Local H (t x) (P x) (q x)) := by
  intro Δ r e k a b hk ha hb
  have h := hp e (((ht.len.slot hq H).lift e).radd H hk)
  refine ((h.and (ha.succ.eq hb)).or (h.neg.and (ha.eq hb))).yes.congr ?_
  intro x
  by_cases p : P (r x) (H.ring.addFn (slot H (R.len (t (r x))) (q (r x))) (k x)) <;>
    simp [Local,inc,p,-Ops.Models.add_eq]

theorem block_sig (ht : Num R Γ t) (hp : Test R Γ P) :
    StepSig R Γ (fun x => Block H (t x) (P x)) := by
  intro Δ r e q a b hq ha hb
  have u := ht.lift e
  exact (u.cap H).rows u.len ha u.len.len hb H
    (S := fun x => Local H (t (r x)) (P (r x)) (q x))
    (local_sig H (P := fun x => P (r x)) u hq (hp.lift e))

theorem count_sig (ht : Num R Γ t) (hd : Num R Γ d) (hb : Num R Γ b)
    (hp : Test R Γ P) :
    Sig R Γ (fun x => Count H (t x) (P x) (d x) (b x)) := by
  unfold Count
  apply (hd.le ht.len).yes.and
  apply (hb.le hd).yes.and
  apply (ht.len.eq (Num.zero _ _)).yes.or
  apply ht.len.bind
  intro Δ s e q hq
  apply (ht.len.lift e).bind
  intro Θ u f r hr
  have g := e.comp f
  have tu := ht.lift g
  have hq' := hq.lift f
  apply ((((tu.len.slot hq' H).radd H hr).eq (hd.lift g))).yes.and
  apply (hr.lt H tu.len.len).yes.and
  apply tu.len.bind
  intro Λ v l a ha
  have t' := tu.lift l
  have q' := hq'.lift l
  have p' : Test R Λ (fun x => P (s (u (v x)))) := fun f => hp ((g.comp l).comp f)
  have m := (t'.cap H).rows t'.len (Num.zero _ _) q' ha H
    (S := fun x => Block H (t (s (u (v x)))) (P (s (u (v x)))))
    (block_sig H (P := fun x => P (s (u (v x)))) t' p')
  exact m.and ((t'.cap H).rows t'.len ha (hr.lift l) (hb.lift (g.comp l)) H
    (S := fun x => Local H (t (s (u (v x)))) (P (s (u (v x)))) (q (u (v x))))
    (local_sig H (P := fun x => P (s (u (v x)))) t' q' p'))

variable (hi : 1 ≤ i) {σ : Val D} {x : Γ.X}
include hi

theorem total (hx : Γ.sat σ x) (ht : Num R Γ t) (hp : Test R Γ P) :
    ∀ j, R.le j (R.len (t x)) → ∃ v, R.le v j ∧ Count H (t x) (P x) j v := by
  let F (y : Γ.X) (j : D) := R.le j (R.len (t y)) → ∃ v,
    R.le v j ∧ Count H (t y) (P y) j v
  have h : Sig R Γ.push (fun y => F y.1 y.2) := by
    have hj := Num.last R Γ
    refine Sig.congr ((hj.le (ht.len.lift Γ.ext)).no.or (hj.bind
      (F := fun y v => Count H (t y.1) (P y.1) y.2 v) ?_)) ?_
    · intro Δ r e v hv
      exact count_sig H (ht.lift (Γ.ext.comp e)) (hj.lift e) hv (hp.lift (Γ.ext.comp e))
    · intro y
      by_cases l : R.le y.2 (R.len (t y.1)) <;> simp [F,l]
  refine FragDef.induct H hi hx (F := F) h
    (fun _ => ⟨_,H.ring.refl _,zero H hi _ _⟩) ?_
  intro j g l
  have lt : H.ring.LT j (R.len (t x)) := by
    rw [H.ring.lt_iff,H.add_eq,H.emb_one]; exact l
  obtain ⟨v,_,v'⟩ := g (H.ring.le_of_lt lt)
  have w := v'.step hi lt
  exact ⟨_,w.2.1,w⟩

omit hi in
open Classical in
noncomputable def value (t : D) (P : D → Prop) (d : D) :=
  if h : ∃ b, Count H t P d b then Classical.choose h else R.zero

variable {z j u : D} {A : D → Prop}
theorem Count.value_eq (a : Count H z A j u) : value H z A j = u := by
  have h : ∃ b, Count H z A j b := ⟨u,a⟩
  rw [value,dif_pos h]
  exact (Classical.choose_spec h).unique hi a

omit hi in
theorem value_bound (t : D) (P : D → Prop) (d : D) : R.le (value H t P d) d := by
  unfold value
  split
  · rename_i h
    exact (Classical.choose_spec h).2.1
  · rw [← H.emb_zero]; exact H.ring.least _

theorem value_step (hx : Γ.sat σ x) (hp : Test R Γ P)
    (hd : H.ring.LT j (R.len z)) :
    value H z (P x) (R.succ j) = inc R (P x) j (value H z (P x) j) := by
  obtain ⟨v,_,c⟩ := total H hi (Ctx.addSat hx z) (Num.param Γ R z)
    (hp.lift (Γ.addExt z)) j (H.ring.le_of_lt hd)
  change Count H z (P x) j v at c
  rw [c.value_eq H hi]
  exact (c.step hi hd).value_eq H hi

theorem graph (ht : Num R Γ t) (hd : Num R Γ d) (hb : Num R Γ b) (hp : Test R Γ P) :
    Both R Γ (fun x => value H (t x) (P x) (d x) = b x) := by
  have outside (x : Γ.X) (q : ¬ R.le (d x) (R.len (t x))) :
      value H (t x) (P x) (d x) = R.zero := by
    rw [value,dif_neg (fun ⟨_,h⟩ => q h.1)]
  have yes := (count_sig H ht hd hb hp).or
    ((hd.le ht.len).no.and ((Num.zero _ _).eq hb).yes)
  have no := (hd.bind (F := fun x v => Count H (t x) (P x) (d x) v ∧ ¬v = b x)
    (fun {_ _} e {_} hv => (count_sig H (ht.lift e) (hd.lift e) hv (hp.lift e)).and
      (hv.eq (hb.lift e)).no)).or ((hd.le ht.len).no.and ((Num.zero _ _).eq hb).no)
  obtain ⟨a,fa,ga⟩ := yes
  obtain ⟨c,fc,gc⟩ := no
  refine ⟨⟨a,fa,?_⟩,⟨c,fc,?_⟩⟩
  · intro σ x hx
    rw [ga σ x hx]
    constructor
    · rintro (h|⟨q,r⟩)
      · exact h.value_eq H hi
      · exact (outside x q).trans r
    · intro r
      dsimp only at r
      by_cases l : R.le (d x) (R.len (t x))
      · obtain ⟨v,_,u⟩ := total H hi hx ht hp (d x) l
        rw [u.value_eq H hi] at r
        exact Or.inl (r ▸ u)
      · exact Or.inr ⟨l,(outside x l).symm.trans r⟩
  · intro σ x hx
    rw [gc σ x hx]
    constructor
    · rintro (⟨v,_,h,g⟩|⟨q,r⟩)
      · rw [h.value_eq H hi]; exact g
      · rw [outside x q]; exact r
    · intro r
      dsimp only at r
      by_cases l : R.le (d x) (R.len (t x))
      · obtain ⟨v,lv,u⟩ := total H hi hx ht hp (d x) l
        rw [u.value_eq H hi] at r
        exact Or.inl ⟨v,lv,u,r⟩
      · rw [outside x l] at r
        exact Or.inr ⟨l,r⟩

theorem valid : Valid H (value H) where
  value_zero t P := (zero H hi t P).value_eq H hi
  value_bound := value_bound H
  value_step {_ _ _ _} hx hp {_ _} l := value_step H hi hx hp l
  graph ht hd hb hp := graph H hi ht hd hb hp

end SIT.FragCount
