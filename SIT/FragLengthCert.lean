import SIT.FragLengthBuild

/-!
# Internal verification of geometric certificates

Strong induction through a length bound is available for a positive
definition, because the additional universal quantifier is sharp.
This is used once for building a certificate, and once for checking
all its marked fields from left to right.
-/
namespace SIT.FragLengthGraph
open Semantics FragBuss FragMask FragDef
variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i)
    {Γ : Ctx D} {p m t j x : Fn Γ}

theorem field_sig (ht : Num R Γ t) (hp : Num R Γ p) (hj : Num R Γ j) :
    Sig R Γ (fun y => Field H (t y) (p y) (j y)) := by
  refine Sig.congr (P := fun y => ∃ q, R.le q (t y) ∧ ∃ r, R.le r (t y) ∧
      H.ring.addFn (H.ring.mulFn (H.ring.addFn (H.ring.mulFn q (p y)) (j y)) (p y)) r = t y ∧
      H.ring.LT r (p y) ∧ H.ring.LT (j y) (p y)) ?_ ?_
  · apply ht.bind
    intro Δ s e q hq
    apply (ht.lift e).bind
    intro Θ u f r hr
    have a := hp.lift (e.comp f)
    have b := hj.lift (e.comp f)
    have c := ((hq.lift f).rmul H a).radd H b
    exact ((((c.rmul H a).radd H hr).eq (ht.lift (e.comp f))).and
      ((hr.lt H a).and (b.lt H a))).yes
  intro y
  constructor
  · rintro ⟨q,_,r,_,h⟩; exact ⟨q,r,h⟩
  · rintro ⟨q,r,e,l,k⟩
    have h := H.ring.lt_of_le_of_lt (H.ring.least _) l
    refine ⟨q,?_,r,?_,e,l,k⟩ <;> rw [← e]
    · exact H.ring.trans (H.ring.le_mul_of_pos_right _ h)
        (H.ring.trans (H.ring.le_add_right _ _)
          (H.ring.trans (H.ring.le_mul_of_pos_right _ h) (H.ring.le_add_right _ _)))
    · exact H.ring.le_add_left _ _

variable (hi : 1 ≤ i)
include hi

omit hi in
private theorem classical_or {a b : Prop} : (¬ a ∨ b) ↔ (a → b) := by
  by_cases h : a <;> simp [h]

theorem active_sig (hm : Num R Γ m) (ht : Num R Γ t) (hj : Num R Γ j) :
    Sig R Γ (fun y => bit H (m y) (j y) →
      ∃ p, R.le p (m y) ∧ H.lenOps.Jump (j y) p ∧ Field H (t y) p (j y)) := by
  refine Sig.congr ((hm.bit hj H hi).no.or (hm.bind
    (F := fun y p => H.lenOps.Jump (j y) p ∧ Field H (t y) p (j y)) ?_)) ?_
  · intro Δ r e p hp
    exact ((hj.lift e).jump hp H).yes.and (field_sig H (ht.lift e) hp (hj.lift e))
  · intro y
    exact classical_or

theorem exact_sig (hm : Num R Γ m) (ht : Num R Γ t) :
    Sig R Γ (fun y => Exact H (m y) (t y)) := by
  unfold Exact
  apply hm.allPos
  have hk := Num.last R Γ
  have hu := hm.lift Γ.ext
  have h1 := active_sig H hi hu (ht.lift Γ.ext) hk
  have h2 := (hk.eq (Num.zero R _)).yes.or (hu.len.bind
    (F := fun y l => H.ring.LT l y.2 ∧ bit H (m y.1) l ∧ R.half y.2 = l)
    (fun {_ _} e {_} hl => ((hl.lt H (hk.lift e)).and
      (((hu.lift e).bit hl H hi).and ((hk.half.lift e).eq hl))).yes))
  refine (h1.and ((hu.bit hk H hi).no.or h2)).congr ?_
  intro y
  dsimp only
  by_cases a : bit H (m y.1) y.2 <;> simp only [a,true_implies,false_implies,not_true,
    not_false_eq_true,false_or,true_or,and_self]

theorem built_sig (hx : Num R Γ x) (hj : Num R Γ j) :
    Sig R Γ (fun y => Built H (x y) (j y)) := by
  unfold Built
  apply hx.twice.bind
  intro Δ r e p hp
  apply ((hj.lift e).jump hp H).yes.and
  have hd := (Num.emb H Δ 2).rmul H hp
  apply hd.bind
  intro Θ s f m hm
  apply (hm.lt H (hd.lift f)).yes.and
  apply (hm.bit (hj.lift (e.comp f)) H hi).yes.and
  have hu := (hp.rmul H hp).lift f
  apply hu.bind
  intro Λ u g t ht
  exact (ht.lt H (hu.lift g)).yes.and (exact_sig H hi (hm.lift g) ht)

theorem strong {P : Γ.X → D → Prop} {σ : Val D} {a : Γ.X} (ha : Γ.sat σ a)
    (hx : Num R Γ x)
    (hp : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Sig R Δ (fun y => P (r y) (v y)))
    (step : ∀ j, R.le j (R.len (x a)) → (∀ k, H.ring.LT k j → P a k) → P a j) :
    ∀ j, R.le j (R.len (x a)) → P a j := by
  let F (y : Γ.X) (d : D) := ∀ j, R.le j (R.len (x y)) → H.ring.LT j d → P y j
  have sg : Sig R Γ.push (fun y => F y.1 y.2) := by
    unfold F
    apply (hx.lift Γ.ext).allPos
    have hd := (Num.last R Γ).lift Γ.push.ext
    have hj := Num.last R Γ.push
    exact ((hj.lt H hd).no.or (hp (Γ.ext.comp Γ.push.ext) hj)).congr
      (fun _ => classical_or)
  have next (d : D) (h : F a d) : F a (R.succ d) := by
    intro j l s
    unfold Functional.Ops.succ at s
    rw [← H.emb_one,← H.add_eq,H.ring.lt_succ_iff] at s
    rcases H.ring.lt_or_eq_of_le s with lt|rfl
    · exact h _ l lt
    · exact step _ l (fun k u => h _ (H.ring.trans (H.ring.le_of_lt u) l) u)
  have start : F a R.zero := by
    intro j _ s
    rw [← H.emb_zero] at s
    exact (s (H.ring.least _)).elim
  intro j l
  exact FragDef.induct H hi ha (F := F) sg start next (H.ring.addFn j (H.ring.emb 1))
    j l (H.ring.lt_succ _)

theorem build (x : D) : ∀ j, R.le j (R.len x) → Built H x j := by
  have h := Ctx.addSat (Ctx.start R) x
  refine strong H hi h (Num.param _ R x) (P := fun _ j => Built H x j)
    (fun {_ _} e {_} hj => built_sig H hi ((Num.param _ R x).lift e) hj) ?_
  intro j l ih
  by_cases ne : j = R.zero
  · subst j; exact built_zero H x
  obtain ⟨_,b,hp,_⟩ := H.bit_power (x := x) l
  exact append H hi hp b ne (ih _ (half_lt H ne))

variable {H} {m t p j : D}
theorem Good.active (h : Good H m t) :
    ∀ k, R.le k (R.len m) → bit H m k →
      ∃ p, R.le p m ∧ H.lenOps.Jump k p ∧ Field H t p k := by
  have u := Ctx.addSat (Ctx.addSat (Ctx.start R) m) t
  have hm := (Num.param (Ctx.unit D) R m).lift (((Ctx.unit D).addParam m).addExt t)
  have ht := Num.param ((Ctx.unit D).addParam m) R t
  refine strong H hi u hm (P := fun _ k => bit H m k →
    ∃ p, R.le p m ∧ H.lenOps.Jump k p ∧ Field H t p k)
    (fun {_ _} e {_} hk => active_sig H hi (hm.lift e) (ht.lift e) hk) ?_
  intro k l ih b
  obtain ⟨s,_,hs,_⟩ := H.bit_power (x := m) l
  refine ⟨s,(hs.le_iff _).mpr (bit_length H b),hs,?_⟩
  obtain ⟨a,fa,v⟩ := h s (H.jump_pow hi hs) ((Mark.bit_iff hs).mpr b)
  have ha : H.lenOps.Jump a s := by
    rcases v with ⟨rfl,rfl⟩|⟨q,w,hq,lt,mq,fw,link⟩
    · exact H.lenOps.jump_zero
    obtain ⟨j,hj⟩ := H.pow_jump hi hq
    obtain ⟨v,_,hv,fv⟩ := ih j ((hj.lt_iff hs).mp lt) ((Mark.bit_iff hj).mp mq)
    obtain rfl := hj.unique hv
    rw [fw.unique fv] at link
    exact link_jump H hi link hj
  have e := H.ring.add_cancel (ha.2.symm.trans hs.2)
  exact e ▸ fa

theorem cert_iff : Certificate H j p ↔ H.lenOps.Jump j p := by
  constructor
  · rintro ⟨m,t,pw,mk,f,h⟩
    obtain ⟨k,hk⟩ := H.pow_jump hi pw
    have b := (Mark.bit_iff hk).mp mk
    obtain ⟨u,_,hu,fu⟩ := h.active hi k (H.ring.le_of_lt (bit_length H b)) b
    obtain rfl := hk.unique hu
    rw [f.unique fu]; exact hk
  · intro g
    have l : R.le j (R.len p) := by
      rw [← H.len_eq,g.2]; exact H.ring.le_add_right _ _
    exact (build H hi p j l).cert hi g

end SIT.FragLengthGraph
