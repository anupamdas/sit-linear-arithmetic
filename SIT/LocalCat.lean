import SIT.LocalWord

/-!
# Bounded tests for concatenation and proof lines

All additional word witnesses are bounded in scale by the original
word. The sole product witness in a concatenation is bounded by the
raw payload of its result.
-/

namespace SIT.Semantics.RingOps.Word

variable {D : Type} {M : Str D} {R : RingOps M} (ind : M.Induction)

theorem left_le_cat_scale (a b : R.Word) : M.le a.scale (cat ind a b).scale :=
  R.le_mul_of_pos_right _ ((R.pos_iff _).mpr b.scale_ne)

theorem right_le_cat_scale (a b : R.Word) : M.le b.scale (cat ind a b).scale :=
  R.le_mul_of_pos_left _ ((R.pos_iff _).mpr a.scale_ne)

theorem cat_iff (p a b : R.Word) :
    (R.mulFn a.scale b.scale = p.scale ∧
      ∃ d, M.le d p.raw ∧ R.mulFn a.scale b.raw = d ∧ R.addFn a.raw d = p.raw) ↔
    p = (R.stream ind).cat a b := by
  constructor
  · rintro ⟨hs, d, _, rfl, he⟩
    exact ext hs.symm he.symm
  · rintro rfl
    exact ⟨rfl, _, R.le_add_left _ _, rfl, rfl⟩

theorem breakAt_iff (p : R.Word) :
    let S := R.stream ind
    (p = S.empty ∨ ∃ r : R.Word, M.le r.scale p.scale ∧ p = S.cat r S.sep) ↔ S.breakAt p := by
  intro S
  apply or_congr Iff.rfl
  constructor
  · exact fun ⟨r, _, he⟩ => ⟨r, he⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, left_le_cat_scale ind r S.sep, rfl⟩

theorem clean_iff (p : R.Word) :
    let S := R.stream ind
    (¬ ∃ u : R.Word, M.le u.scale p.scale ∧
       ∃ v : R.Word, M.le v.scale p.scale ∧
       ∃ w : R.Word, M.le w.scale p.scale ∧ w = S.cat u S.sep ∧ p = S.cat w v) ↔
      S.clean p := by
  intro S
  apply not_congr
  constructor
  · rintro ⟨u, _, v, _, w, _, rfl, he⟩
    exact ⟨u, v, he⟩
  · rintro ⟨u, v, rfl⟩
    have hw := left_le_cat_scale ind (S.cat u S.sep) v
    exact ⟨u, R.trans (left_le_cat_scale ind u S.sep) hw,
      v, right_le_cat_scale ind (S.cat u S.sep) v, _, hw, rfl, rfl⟩

theorem segment_iff (p r a : R.Word) :
    let S := R.stream ind
    (S.breakAt r ∧ S.clean a ∧
       ∃ s : R.Word, M.le s.scale p.scale ∧
       ∃ t : R.Word, M.le t.scale p.scale ∧
       ∃ v : R.Word, M.le v.scale p.scale ∧
         s = S.cat r a ∧ t = S.cat s S.sep ∧ p = S.cat t v) ↔
      S.segment p r a := by
  intro S
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨s, _, t, _, v, _, rfl, rfl, he⟩
    exact ⟨v, he⟩
  · rintro ⟨v, rfl⟩
    let s := S.cat r a
    let t := S.cat s S.sep
    have ht := left_le_cat_scale ind t v
    exact ⟨s, R.trans (left_le_cat_scale ind s S.sep) ht, t, ht, v,
      right_le_cat_scale ind t v, rfl, rfl, rfl⟩

theorem segment_bounds {p r a : R.Word} (h : (R.stream ind).segment p r a) :
    M.le r.scale p.scale ∧ M.le a.scale p.scale := by
  obtain ⟨_, _, s, hs, _, _, _, _, rfl, _⟩ := (segment_iff ind _ _ _).mpr h
  exact ⟨R.trans (left_le_cat_scale ind r a) hs, R.trans (right_le_cat_scale ind r a) hs⟩

theorem member_iff (p a : R.Word) :
    let S := R.stream ind
    (∃ r : R.Word, M.le r.scale p.scale ∧ S.segment p r a) ↔ S.member p a := by
  intro S
  constructor
  · exact fun ⟨r, _, h⟩ => ⟨r, h⟩
  · exact fun ⟨r, h⟩ => ⟨r, (segment_bounds ind h).1, h⟩

end SIT.Semantics.RingOps.Word

namespace SIT.Local

open Semantics.RingOps

variable {m : Param.Model} {Γ : Ctx m} {p a b r : WFun Γ}

theorem WNum.cat (hp : WNum Γ p) (ha : WNum Γ a) (hb : WNum Γ b) :
    Pred Γ (fun x => p x = (m.R.stream m.ind).cat (a x) (b x)) := by
  refine Pred.congr ?_ (fun x => Word.cat_iff m.ind (p x) (a x) (b x))
  refine (ha.scale.mul hb.scale hp.scale).and ?_
  apply Pred.bex hp.raw
  intro Δ ρ e d hd
  exact ((ha.scale.lift e).mul (hb.raw.lift e) hd).and ((ha.raw.lift e).add hd (hp.raw.lift e))

theorem WNum.breakAt (hp : WNum Γ p) (k : Constants Γ) :
    Pred Γ (fun x => (m.R.stream m.ind).breakAt (p x)) := by
  refine Pred.congr ?_ (fun x => Word.breakAt_iff m.ind (p x))
  refine (hp.eq k.empty).or ?_
  apply Pred.exWord k hp.scale
  intro Δ ρ e t ht
  exact (hp.lift e).cat ht (k.lift e).sep

/-- Three word witnesses with a shared bound, available together in one context. -/
theorem Pred.exWord3 (k : Constants Γ) {n : Γ.X → m.D} (hn : Num Γ n)
    {q : Γ.X → m.R.Word → m.R.Word → m.R.Word → Prop}
    (hq : ∀ {Δ : Ctx m} {ρ : Δ.X → Γ.X}, Ext Δ Γ ρ →
      ∀ {u v w : WFun Δ}, WNum Δ u → WNum Δ v → WNum Δ w →
        Pred Δ (fun x => q (ρ x) (u x) (v x) (w x))) :
    Pred Γ (fun x => ∃ u : m.R.Word, m.M.le u.scale (n x) ∧
      ∃ v : m.R.Word, m.M.le v.scale (n x) ∧
      ∃ w : m.R.Word, m.M.le w.scale (n x) ∧ q x u v w) := by
  apply Pred.exWord k hn
  intro Δ ρ e u hu
  apply Pred.exWord (k.lift e) (hn.lift e)
  intro Θ s f v hv
  apply Pred.exWord (k.lift (e.comp f)) (hn.lift (e.comp f))
  intro Ω t g w hw
  exact hq ((e.comp f).comp g) (hu.lift (f.comp g)) (hv.lift g) hw

theorem WNum.clean (hp : WNum Γ p) (k : Constants Γ) :
    Pred Γ (fun x => (m.R.stream m.ind).clean (p x)) := by
  refine Pred.congr ?_ (fun x => Word.clean_iff m.ind (p x))
  apply Pred.neg
  apply Pred.exWord3 k hp.scale
  intro Δ ρ e u v w hu hv hw
  exact (hw.cat hu (k.lift e).sep).and ((hp.lift e).cat hw hv)

theorem WNum.segment (hp : WNum Γ p) (hr : WNum Γ r) (ha : WNum Γ a) (k : Constants Γ) :
    Pred Γ (fun x => (m.R.stream m.ind).segment (p x) (r x) (a x)) := by
  refine Pred.congr ?_ (fun x => Word.segment_iff m.ind (p x) (r x) (a x))
  refine (hr.breakAt k).and ((ha.clean k).and ?_)
  apply Pred.exWord3 k hp.scale
  intro Δ ρ e s t v hs ht hv
  exact (hs.cat (hr.lift e) (ha.lift e)).and
    ((ht.cat hs (k.lift e).sep).and ((hp.lift e).cat ht hv))

theorem WNum.member (hp : WNum Γ p) (ha : WNum Γ a) (k : Constants Γ) :
    Pred Γ (fun x => (m.R.stream m.ind).member (p x) (a x)) := by
  refine Pred.congr ?_ (fun x => Word.member_iff m.ind (p x) (a x))
  apply Pred.exWord k hp.scale
  intro Δ ρ e r hr
  exact (hp.lift e).segment hr (ha.lift e) (k.lift e)

end SIT.Local
