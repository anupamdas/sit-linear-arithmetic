import SIT.ScanDef
import SIT.ScanPairs
namespace SIT.Scan
open Semantics.RingOps
open Param (Model)
variable {m : Model} {a b c d p q u v x y z f g : m.R.Word} {H : Test}

theorem square_extend (x y a b d : m.R.Word) (ha : One a) (hb : One b) (hd : One d) :
    sq (y ⋄ d) = ((x ⋄ a) ⋄ b).scale ↔ sq y = x.scale := by
  simp only [sq,scaleJoin,show a.scale = d.scale from ha.trans hd.symm,
    show b.scale = d.scale from hb.trans hd.symm]
  rw [← m.R.mul_assoc, m.R.mul_assoc y.scale d.scale y.scale,
    m.R.mul_comm d.scale y.scale, ← m.R.mul_assoc]
  constructor
  · exact fun h => m.R.mul_cancel d.scale_ne (m.R.mul_cancel d.scale_ne h)
  · intro h; rw [h]

theorem even_snoc (ha : One a) (hb : One b) (hd : One d) :
    Even H ((x ⋄ a) ⋄ b) (y ⋄ d) ↔ Even H x y ∧ d = emit H y a b := by
  constructor
  · intro h
    exact ⟨⟨(square_extend x y a b d ha hb hd).mp h.1,
      fun q hq p e he he' g hg hs => h.2 q (hq.extend d) p e he he' g
        ((hg.extend a).extend b) hs⟩,
      h.2 _ (.refl _) _ _ rfl hd _ (.refl _) h.1 _ _ rfl hb _ _ rfl ha⟩
  rintro ⟨h,rfl⟩
  have hs := (square_extend _ _ _ _ _ ha hb hd).mpr h.1
  refine ⟨hs,?_⟩
  rintro _ ⟨r,hr⟩ p e rfl he g hg hscale u b' hu hb' f a' hf ha'
  by_cases er : r = (m.R.stream m.ind).empty
  · rw [er,rightId] at hr
    obtain ⟨rfl,rfl⟩ := end_unique hr hd he
    have eg := hg.eq (hscale.symm.trans hs)
    obtain ⟨eu,eb⟩ := end_unique (hu.symm.trans eg) hb' hb
    obtain ⟨ef,ea⟩ := end_unique (hf.symm.trans eu) ha' ha
    rw [eb,ea]
  obtain ⟨t,l,rfl,hl⟩ := last er
  rw [← assoc] at hr
  have hq : Pref (p ⋄ e) y := ⟨_,(end_unique hr hd hl).1⟩
  have lg : m.M.le g.scale x.scale := by
    rw [← hscale,← h.1]
    exact m.R.mul_le_mul hq.le hq.le
  rw [assoc] at hg
  exact h.2 _ hq _ _ rfl he _ (hg.restrict lg) hscale _ _ hu hb' _ _ hf ha'

theorem Even.nil_iff (h : Even H x y) :
    x = (m.R.stream m.ind).empty ↔ y = (m.R.stream m.ind).empty := by
  change x = Word.empty _ ↔ y = Word.empty _
  rw [Word.eq_empty,Word.eq_empty,← h.1]
  constructor
  · intro hs; exact (m.R.dvd_one_iff _).mp ⟨_,hs⟩
  · intro he; rw [sq,he,m.R.one_mul]

theorem Even.back (h : Even H (x ⋄ b) y) (hb : One b) :
    ∃ z a p, x = z ⋄ a ∧ One a ∧ Even H z p ∧ y = p ⋄ emit H p a b := by
  have hy : y ≠ (m.R.stream m.ind).empty :=
    fun he => hb.ne ((m.R.stream m.ind).unit (h.nil_iff.mpr he)).2
  obtain ⟨p,d,rfl,hd⟩ := last hy
  have hx : x ≠ (m.R.stream m.ind).empty := by
    intro he
    have hs := h.1
    rw [he,leftId] at hs
    have lt := shorter (m := m) (m.R.stream m.ind).empty hd
    rw [leftId] at lt
    have hpos := (m.R.mul_lt_left _ _ _ d.scale_ne).mpr lt
    change m.R.LT (m.R.mulFn _ (m.R.emb 1)) _ at hpos
    rw [m.R.mul_one] at hpos
    apply hpos
    have hd' : m.M.le d.scale (p ⋄ d).scale := Word.right_le_cat_scale m.ind p d
    exact m.R.trans (m.R.mul_le_mul hd' hd') ((hs.trans (hb.trans hd.symm)) ▸ m.R.refl _ : m.M.le (sq (p ⋄ d)) d.scale)
  obtain ⟨z,a,rfl,ha⟩ := last hx
  obtain ⟨hz,he⟩ := (even_snoc ha hb hd).mp h
  exact ⟨_,_,_,rfl,ha,hz,by rw [he]⟩

def Half (H : Test) (x y a : m.R.Word) : Prop :=
  (a = (m.R.stream m.ind).empty ∧ Even H x y) ∨
    (One a ∧ ∃ z, x = z ⋄ a ∧ Even H z y)

theorem Half.split (h : Half H x y a) :
    ∃ z, x = z ⋄ a ∧ (a = (m.R.stream m.ind).empty ∨ One a) ∧ Even H z y := by
  rcases h with ⟨rfl,h⟩ | ⟨ha,z,rfl,h⟩
  · exact ⟨_,(rightId _).symm,.inl rfl,h⟩
  · exact ⟨_,rfl,.inr ha,h⟩

theorem Half.le (h : Half H x y a) : m.M.le (sq y) x.scale ∧ m.M.le a.scale x.scale := by
  obtain ⟨z,rfl,_,hz⟩ := h.split
  rw [hz.1]
  exact ⟨Word.left_le_cat_scale m.ind _ _,Word.right_le_cat_scale m.ind _ _⟩

theorem Half.bounds (h : Half H x y a) : m.M.le y.scale x.scale ∧ m.M.le a.scale x.scale :=
  ⟨m.R.trans (m.R.le_mul_of_pos_right _ ((m.R.pos_iff _).mpr y.scale_ne)) h.le.1,h.le.2⟩

theorem Half.short (h : Half H x y a) (hx : x ≠ (m.R.stream m.ind).empty) :
    m.R.LT y.scale x.scale := by
  by_cases e : y = (m.R.stream m.ind).empty
  · subst y
    exact m.R.lt_of_le_of_ne h.bounds.1 (fun he => hx ((Word.eq_empty x).mpr he.symm))
  have ht := m.R.lt_of_le_of_ne ((m.R.one_le_iff _).mpr y.scale_ne)
    (fun he => e ((Word.eq_empty y).mpr he.symm))
  have hl := (m.R.mul_lt_left _ _ _ y.scale_ne).mpr ht
  rw [m.R.mul_one] at hl
  exact m.R.lt_of_lt_of_le hl h.le.1

def Ready (H : Test) (x : m.R.Word) :=
  ∃ y a, Half H x y a ∧ (m.R.stream m.ind).clean y ∧
    ∀ v b, Half H x v b → v = y ∧ b = a

theorem ready_nil (H : Test) (m : Model) : Ready H (m.R.stream m.ind).empty := by
  refine ⟨_,_,.inl ⟨rfl,even_nil H m⟩,(m.R.stream m.ind).clean_empty,?_⟩
  rintro v b (⟨rfl,h⟩|⟨hb,u,h,_⟩)
  · exact ⟨h.nil_iff.mp rfl,rfl⟩
  · exact (hb.ne ((m.R.stream m.ind).unit h.symm).2).elim

theorem Ready.next (h : Ready H x) (hb : One b) : Ready H (x ⋄ b) := by
  obtain ⟨y,a,h,hy,hu⟩ := h
  rcases h with ⟨rfl,h⟩|⟨ha,z,rfl,h⟩
  · refine ⟨_,_,.inr ⟨hb,x,rfl,h⟩,hy,?_⟩
    rintro v d (⟨_,he⟩|⟨hd,q,hq,hv⟩)
    · obtain ⟨z,c,p,rfl,hc,hp,_⟩ := he.back hb
      exact (hc.ne (hu p c (.inr ⟨hc,z,rfl,hp⟩)).2).elim
    obtain ⟨rfl,rfl⟩ := end_unique hq hb hd
    exact ⟨(hu v _ (.inl ⟨rfl,hv⟩)).1,rfl⟩
  · have hs : Even H ((z ⋄ a) ⋄ b) (y ⋄ emit H y a b) :=
      (even_snoc ha hb (one_output _)).mpr ⟨h,rfl⟩
    refine ⟨_,_,.inl ⟨rfl,hs⟩,(m.R.stream m.ind).clean_cat hy (clean_output _),?_⟩
    rintro v d (⟨rfl,he⟩|⟨hd,q,hq,hv⟩)
    · obtain ⟨u,c,p,e,hc,hp,rfl⟩ := he.back hb
      obtain ⟨rfl,rfl⟩ := end_unique e ha hc
      rw [(hu p _ (.inr ⟨ha,z,rfl,hp⟩)).1]; exact ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := end_unique hq hb hd
    exact (ha.ne (hu v _ (.inl ⟨rfl,hv⟩)).2.symm).elim

end SIT.Scan

namespace SIT.UniformB
open Scan
open Param (Ctx WFun Model)
variable {Γ : Ctx} {H : Test} {x y a : WFun Γ}

theorem WNum.half (hx : WNum Γ x) (hy : WNum Γ y) (ha : WNum Γ a)
    (k : Constants Γ) (hH : TestDef H) : Pred Γ (fun m i => Half H (x m i) (y m i) (a m i)) := by
  refine ((ha.eq k.empty).and (hx.even hy k hH)).or ((ha.oneDigit k).and ?_)
  refine (hx.cut k (P := fun m i z u => u = a m i ∧ Even H z (y m i)) ?_).congr ?_
  · intro Δ ρ e z u hz hu
    exact (hu.eq (ha.lift e)).and (hz.even (hy.lift e) (k.lift e) hH)
  intro m i
  constructor
  · rintro ⟨z,u,e,rfl,h⟩; exact ⟨z,e,h⟩
  · rintro ⟨z,e,h⟩; exact ⟨z,_,e,rfl,h⟩

private theorem ready_iff {m : Model} (x : m.R.Word) (H : Test) : Ready H x ↔
    ∃ y : m.R.Word, m.M.le y.scale x.scale ∧ ∃ a : m.R.Word, m.M.le a.scale x.scale ∧
      Half H x y a ∧ (m.R.stream m.ind).clean y ∧
      ∀ v : m.R.Word, m.M.le v.scale x.scale → ∀ b : m.R.Word, m.M.le b.scale x.scale →
        Half H x v b → v = y ∧ b = a := by
  constructor
  · rintro ⟨y,a,h,c,u⟩; exact ⟨y,h.bounds.1,a,h.bounds.2,h,c,fun v _ b _ => u v b⟩
  · rintro ⟨y,_,a,_,h,c,u⟩
    exact ⟨y,a,h,c,fun v b e => u v e.bounds.1 b e.bounds.2 e⟩

theorem WNum.ready (hx : WNum Γ x) (k : Constants Γ) (hH : TestDef H) :
    Pred Γ (fun m i => Ready H (x m i)) := by
  refine Pred.congr ?_ (fun m i => (ready_iff (x m i) H).symm)
  apply Pred.exWord2 k hx.scale
  intro Δ ρ e y a hy ha
  refine ((hx.lift e).half hy ha (k.lift e) hH).and ((hy.clean (k.lift e)).and ?_)
  apply Pred.allWord (k.lift e) (hx.scale.lift e)
  intro Θ σ f v hv
  apply Pred.allWord (k.lift (e.comp f)) (hx.scale.lift (e.comp f))
  intro Ω τ g b hb
  have t := e.comp (f.comp g)
  exact ((hx.lift t).half (hv.lift g) hb (k.lift t) hH).imp
    (((hv.lift g).eq (hy.lift (f.comp g))).and (hb.eq (ha.lift (f.comp g))))

end SIT.UniformB

namespace SIT.Scan
open UniformB
open Param (Model)
theorem run {H : Test} (hH : TestDef H) {m : Model} (x : m.R.Word) : Ready H x := by
  refine wordInduction (P := fun _ _ w => Ready H w)
    (fun k _ hw => hw.ready k hH) m x.scale ?_ x (m.R.refl _)
  intro w _ ih
  by_cases hw : w = (m.R.stream m.ind).empty
  · rw [hw]; exact ready_nil _ _
  obtain ⟨p,a,rfl,ha⟩ := last hw
  exact (ih p (shorter p ha)).next ha

end SIT.Scan
