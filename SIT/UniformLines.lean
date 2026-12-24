import SIT.UniformCat
import SIT.ParamLines

/-!
# A uniformly bounded check for the ordinary unshared Hilbert proof stream

All quantifiers introduced for lines, prefixes, and rule witnesses are
bounded by input scales. No assumptions on the internal number of lines,
or on the lengths of formulas, are used. The interface to the syntax
recognizers explicitly requires uniform bounded definitions.
-/

namespace SIT.Semantics.RingOps.Word

variable {D : Type} {M : Str D} {R : RingOps M} (ind : M.Induction)
    (L : Lines.Labels R.Word)

theorem member_scale {p a : R.Word} (h : (R.stream ind).member p a) :
    M.le a.scale p.scale := by
  obtain ⟨_,h⟩ := h
  exact (segment_bounds ind h).2

/-- For MP, the witnesses are the minor line, the body of the major
    implication (after its tag), and the major line. -/
theorem mp_iff (r a : R.Word) :
    let S := R.stream ind
    (∃ u : R.Word, M.le u.scale r.scale ∧
      ∃ t : R.Word, M.le t.scale r.scale ∧
      ∃ b : R.Word, M.le b.scale r.scale ∧
        S.member r u ∧ S.member r b ∧ t = S.cat u a ∧ b = S.cat L.impTag t) ↔
    ∃ u, S.member r u ∧ S.member r (S.cat L.impTag (S.cat u a)) := by
  intro S
  constructor
  · rintro ⟨u,_,t,_,b,_,hu,hb,rfl,rfl⟩
    exact ⟨u,hu,hb⟩
  · rintro ⟨u,hu,hb⟩
    have h := member_scale ind hb
    exact ⟨u, member_scale ind hu, _, R.trans (right_le_cat_scale ind L.impTag _) h,
      _, h, hu, hb, rfl, rfl⟩

theorem gen_iff (r a : R.Word) :
    let S := R.stream ind
    (∃ v : R.Word, M.le v.scale a.scale ∧
      ∃ u : R.Word, M.le u.scale a.scale ∧
      ∃ t : R.Word, M.le t.scale a.scale ∧
        L.name v ∧ S.member r u ∧ t = S.cat v u ∧ a = S.cat L.allTag t) ↔
    ∃ v u, L.name v ∧ S.member r u ∧ a = S.cat L.allTag (S.cat v u) := by
  intro S
  constructor
  · rintro ⟨v,_,u,_,t,_,hv,hu,rfl,he⟩
    exact ⟨v,u,hv,hu,he⟩
  · rintro ⟨v,u,hv,hu,rfl⟩
    have h := right_le_cat_scale ind L.allTag (S.cat v u)
    exact ⟨v,R.trans (left_le_cat_scale ind v u) h, u,R.trans (right_le_cat_scale ind v u) h,
      _,h,hv,hu,rfl,rfl⟩

theorem good_iff (p : R.Word) :
    let S := R.stream ind
    (S.breakAt p ∧ ∀ r : R.Word, M.le r.scale p.scale →
      ∀ a : R.Word, M.le a.scale p.scale → S.segment p r a → S.ok L r a) ↔
    S.good (S.ok L) p := by
  intro S
  apply and_congr Iff.rfl
  exact ⟨fun h r a f => h r (segment_bounds ind f).1 a (segment_bounds ind f).2 f,
    fun h r _ a _ => h r a⟩

theorem last_iff (p a : R.Word) :
    let S := R.stream ind
    (∃ r : R.Word, M.le r.scale p.scale ∧ ∃ t : R.Word, M.le t.scale p.scale ∧
      S.breakAt r ∧ t = S.cat r a ∧ p = S.cat t S.sep) ↔
    ∃ r, S.breakAt r ∧ p = S.cat (S.cat r a) S.sep := by
  intro S
  constructor
  · rintro ⟨r,_,t,_,hr,rfl,he⟩
    exact ⟨r,hr,he⟩
  · rintro ⟨r,hr,rfl⟩
    have h := left_le_cat_scale ind (S.cat r a) S.sep
    exact ⟨r,R.trans (left_le_cat_scale ind r a) h,_,h,hr,rfl,rfl⟩

end SIT.Semantics.RingOps.Word

namespace SIT.UniformB
open Semantics.RingOps
open Param (Model Ctx Ext Proj Rel Fun WFun Family)

/-- Boundedness of all the label tests in contexts extending a common
    set of named parameters (for example, constants and a storage cap). -/
structure Defined (Γ : Ctx) (L : Family) : Prop where
  k : Constants Γ
  impTag : WNum Γ (fun m _ => (L m).impTag)
  allTag : WNum Γ (fun m _ => (L m).allTag)
  form : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {f : WFun Δ},
    WNum Δ f → Pred Δ (fun m x => (L m).form (f m x))
  ax : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {f : WFun Δ},
    WNum Δ f → Pred Δ (fun m x => (L m).ax (f m x))
  name : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {f : WFun Δ},
    WNum Δ f → Pred Δ (fun m x => (L m).name (f m x))

variable {Γ Δ : Ctx} {p r a : WFun Γ} {L : Family}

theorem idExt (Γ : Ctx) : Ext Γ Γ (fun _ x => x) :=
  ⟨fun _ h => h, fun h => h⟩

theorem Defined.lift (h : Defined Γ L) {ρ : Proj Δ Γ} (e : Ext Δ Γ ρ) :
    Defined Δ L :=
  ⟨h.k.lift e, h.impTag.lift e, h.allTag.lift e, fun {_ _} f {_} hw => h.form (e.comp f) hw,
    fun {_ _} f {_} hw => h.ax (e.comp f) hw, fun {_ _} f {_} hw => h.name (e.comp f) hw⟩

theorem Defined.ok (h : Defined Γ L) (hr : WNum Γ r) (ha : WNum Γ a) :
    Pred Γ (fun m x => (m.R.stream m.ind).ok (L m) (r m x) (a m x)) := by
  unfold Lines.Stream.ok
  refine (h.form (idExt Γ) ha).and ((h.ax (idExt Γ) ha).or (Pred.or ?_ ?_))
  · refine Pred.congr ?_ (fun m x => Word.mp_iff m.ind (L m) (r m x) (a m x))
    apply Pred.exWord3 h.k hr.scale
    intro Δ ρ e u t b hu ht hb
    have k := h.k.lift e
    exact ((hr.lift e).member hu k).and (((hr.lift e).member hb k).and
      ((ht.cat hu (ha.lift e)).and (hb.cat (h.impTag.lift e) ht)))
  · refine Pred.congr ?_ (fun m x => Word.gen_iff m.ind (L m) (r m x) (a m x))
    apply Pred.exWord3 h.k ha.scale
    intro Δ ρ e v u t hv hu ht
    exact (h.name e hv).and (((hr.lift e).member hu (h.k.lift e)).and
      ((ht.cat hv hu).and ((ha.lift e).cat (h.allTag.lift e) ht)))

theorem Defined.good (h : Defined Γ L) (hp : WNum Γ p) :
    Pred Γ (fun m x => (m.R.stream m.ind).good ((m.R.stream m.ind).ok (L m)) (p m x)) := by
  refine Pred.congr ?_ (fun m x => Word.good_iff m.ind (L m) (p m x))
  refine (hp.breakAt h.k).and ?_
  apply Pred.allWord h.k hp.scale
  intro Δ ρ e r hr
  apply Pred.allWord (h.k.lift e) (hp.scale.lift e)
  intro Θ π f a ha
  have g := e.comp f
  exact ((hp.lift g).segment (hr.lift f) ha (h.k.lift g)).imp
    ((h.lift g).ok (hr.lift f) ha)

theorem Defined.accept (h : Defined Γ L) (hp : WNum Γ p) (ha : WNum Γ a) :
    Pred Γ (fun m x => (m.R.stream m.ind).accept (L m) (p m x) (a m x)) := by
  unfold Lines.Stream.accept
  refine (h.good hp).and ((ha.clean h.k).and ?_)
  refine Pred.congr ?_ (fun m x => Word.last_iff m.ind (p m x) (a m x))
  apply Pred.exWord2 h.k hp.scale
  intro Δ ρ e r t hr ht
  have k := h.k.lift e
  exact (hr.breakAt k).and ((ht.cat hr (ha.lift e)).and ((hp.lift e).cat ht k.sep))

/-- Decode a code without introducing unbounded word quantifiers. -/
theorem Pred.decode (k : Constants Γ) {n : Fun Γ} (hn : Num Γ n)
    {q : ∀ m, Γ.X m → m.R.Word → Prop}
    (hq : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {w : WFun Δ}, WNum Δ w → Pred Δ (fun m x => q m (ρ m x) (w m x))) :
    Pred Γ (fun m x => ∃ w : m.R.Word, w.code = n m x ∧ q m x w) := by
  refine Pred.congr (Pred.exWord k hn
    (p := fun m x w => w.code = n m x ∧ q m x w) ?_) ?_
  · intro Δ ρ e w hw
    exact (hw.raw.add hw.scale (hn.lift e)).and (hq e hw)
  · intro m x
    exact ⟨fun ⟨w,_,h⟩ => ⟨w,h⟩,
      fun ⟨w,he,h⟩ => ⟨w,he ▸ w.scale_le_code,he,h⟩⟩

theorem Defined.acceptCode (h : Defined Γ L) {p a : Fun Γ} (hp : Num Γ p) (ha : Num Γ a) :
    Pred Γ (fun m x => ∃ w z : m.R.Word, w.code = p m x ∧ z.code = a m x ∧
      (m.R.stream m.ind).accept (L m) w z) := by
  refine Pred.congr (Pred.decode h.k hp
    (q := fun m x w => ∃ z : m.R.Word, z.code = a m x ∧
      (m.R.stream m.ind).accept (L m) w z) ?_) ?_
  · intro Δ ρ e w hw
    apply Pred.decode (h.k.lift e) (ha.lift e)
    intro Θ π f z hz
    exact (h.lift (e.comp f)).accept (hw.lift f) hz
  · intro m x
    exact ⟨fun ⟨w,hw,z,hz,h⟩ => ⟨w,z,hw,hz,h⟩,fun ⟨w,z,hw,hz,h⟩ => ⟨w,hw,z,hz,h⟩⟩

end SIT.UniformB
