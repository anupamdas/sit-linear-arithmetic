import SIT.UniformCat
import SIT.RowStream

/-!
# Bounded definitions for the auxiliary table in arbitrary models

Each component of a table occurrence, including its starting prefix,
is bounded by the scale of the table. The defining formulas below have
bounded quantifiers only. Their standard syntax works across all models.
-/

namespace SIT.Semantics.RingOps.Word

variable {D : Type} {M : Str D} {R : RingOps M} (ind : M.Induction)

theorem push_iff (t r a : R.Word) :
    let S := R.stream ind
    (∃ s : R.Word, M.le s.scale t.scale ∧ s = S.cat r a ∧ t = S.cat s S.sep) ↔
    t = S.push r a := by
  intro S
  constructor
  · rintro ⟨s,_,rfl,h⟩
    exact h
  · rintro rfl
    exact ⟨_,left_le_cat_scale ind _ S.sep,rfl,rfl⟩

theorem row_bounds {t r a b : R.Word} (h : (R.stream ind).row t r a b) :
    M.le r.scale t.scale ∧ M.le a.scale t.scale ∧ M.le b.scale t.scale := by
  let S := R.stream ind
  have h₂ := S.segment_before h.2.2.2 (S.push_break _ _) h.2.1.1
  have h₁ := S.segment_before h₂ h.1 S.clean_empty
  exact ⟨(segment_bounds ind h₁).1,(segment_bounds ind h₂).2,(segment_bounds ind h.2.2.2).2⟩

theorem row_iff (t r a b : R.Word) :
    let S := R.stream ind
    (S.breakAt r ∧ S.entry a ∧ S.entry b ∧
      ∃ u : R.Word, M.le u.scale t.scale ∧ ∃ v : R.Word, M.le v.scale t.scale ∧
        u = S.push r S.empty ∧ v = S.push u a ∧ S.segment t v b) ↔
    S.row t r a b := by
  intro S
  constructor
  · rintro ⟨hr,ha,hb,u,_,v,_,rfl,rfl,h⟩
    exact ⟨hr,ha,hb,h⟩
  · rintro ⟨hr,ha,hb,h⟩
    have hp := S.segment_before h (S.push_break _ _) ha.1
    exact ⟨hr,ha,hb,_,(segment_bounds ind hp).1,_,(segment_bounds ind h).1,rfl,rfl,h⟩

theorem lookup_iff (t a b : R.Word) :
    let S := R.stream ind
    (∃ r : R.Word, M.le r.scale t.scale ∧ S.row t r a b) ↔ S.lookup t a b := by
  intro S
  constructor
  · exact fun ⟨r,_,h⟩ => ⟨r,h⟩
  · exact fun ⟨r,h⟩ => ⟨r,(row_bounds ind h).1,h⟩

theorem allRows_iff (t : R.Word) (P : R.Word → R.Word → R.Word → Prop) :
    let S := R.stream ind
    (∀ r : R.Word, M.le r.scale t.scale → ∀ a : R.Word, M.le a.scale t.scale →
      ∀ b : R.Word, M.le b.scale t.scale → S.row t r a b → P r a b) ↔
    ∀ r a b, S.row t r a b → P r a b := by
  intro S
  constructor
  · intro f r a b h
    obtain ⟨hr,ha,hb⟩ := row_bounds ind h
    exact f r hr a ha b hb h
  · exact fun f r _ a _ b _ => f r a b

end SIT.Semantics.RingOps.Word

namespace SIT.UniformB
open Semantics.RingOps
open Param (Model Ctx Ext Proj Rel Fun WFun)

variable {Γ : Ctx} {t r a b : WFun Γ}

theorem WNum.push (ht : WNum Γ t) (hr : WNum Γ r) (ha : WNum Γ a) (k : Constants Γ) :
    Pred Γ (fun m x => t m x = (m.R.stream m.ind).push (r m x) (a m x)) := by
  refine Pred.congr ?_ (fun m x => Word.push_iff m.ind (t m x) (r m x) (a m x))
  apply Pred.exWord k ht.scale
  intro Δ ρ e s hs
  exact (hs.cat (hr.lift e) (ha.lift e)).and ((ht.lift e).cat hs (k.lift e).sep)

theorem WNum.entry (ha : WNum Γ a) (k : Constants Γ) :
    Pred Γ (fun m x => (m.R.stream m.ind).entry (a m x)) :=
  (ha.clean k).and (ha.eq k.empty).neg

theorem WNum.row (ht : WNum Γ t) (hr : WNum Γ r) (ha : WNum Γ a) (hb : WNum Γ b)
    (k : Constants Γ) :
    Pred Γ (fun m x => (m.R.stream m.ind).row (t m x) (r m x) (a m x) (b m x)) := by
  refine Pred.congr ?_ (fun m x => Word.row_iff m.ind (t m x) (r m x) (a m x) (b m x))
  refine (hr.breakAt k).and ((ha.entry k).and ((hb.entry k).and ?_))
  apply Pred.exWord2 k ht.scale
  intro Δ ρ e u v hu hv
  have kk := k.lift e
  exact (hu.push (hr.lift e) kk.empty kk).and ((hv.push hu (ha.lift e) kk).and
    ((ht.lift e).segment hv (hb.lift e) kk))

theorem WNum.lookup (ht : WNum Γ t) (ha : WNum Γ a) (hb : WNum Γ b) (k : Constants Γ) :
    Pred Γ (fun m x => (m.R.stream m.ind).lookup (t m x) (a m x) (b m x)) := by
  refine Pred.congr ?_ (fun m x => Word.lookup_iff m.ind (t m x) (a m x) (b m x))
  apply Pred.exWord k ht.scale
  intro Δ ρ e r hr
  exact (ht.lift e).row hr (ha.lift e) (hb.lift e) (k.lift e)

/-- Check an arbitrary bounded predicate at every row. -/
theorem WNum.allRows (ht : WNum Γ t) (k : Constants Γ)
    {P : ∀ m, Γ.X m → m.R.Word → m.R.Word → m.R.Word → Prop}
    (hP : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {r a b : WFun Δ}, WNum Δ r → WNum Δ a → WNum Δ b →
        Pred Δ (fun m x => P m (ρ m x) (r m x) (a m x) (b m x))) :
    Pred Γ (fun m x => ∀ r a b, (m.R.stream m.ind).row (t m x) r a b → P m x r a b) := by
  refine Pred.congr ?_ (fun m x => Word.allRows_iff m.ind (t m x) (P m x))
  apply Pred.allWord k ht.scale
  intro Δ ρ e r hr
  apply Pred.allWord (k.lift e) (ht.scale.lift e)
  intro Θ σ f a ha
  apply Pred.allWord (k.lift (e.comp f)) (ht.scale.lift (e.comp f))
  intro Ω τ g b hb
  have h := (e.comp f).comp g
  have rr := hr.lift (f.comp g)
  have aa := ha.lift g
  exact ((ht.lift h).row rr aa hb (k.lift h)).imp (hP h rr aa hb)

theorem WNum.uniqueKeys (ht : WNum Γ t) (k : Constants Γ) :
    Pred Γ (fun m x => (m.R.stream m.ind).uniqueKeys (t m x)) := by
  refine Pred.congr ?_ (fun m x => show (∀ r a b, (m.R.stream m.ind).row (t m x) r a b →
    ∀ s d c, (m.R.stream m.ind).row (t m x) s d c → a = d → r = s ∧ b = c) ↔ _ from ?_)
  · apply ht.allRows k
    intro Δ ρ e r a b hr ha hb
    apply (ht.lift e).allRows (k.lift e)
    intro Θ σ f s d c hs hd hc
    exact ((ha.lift f).eq hd).imp (((hr.lift f).eq hs).and ((hb.lift f).eq hc))
  · constructor
    · exact fun h r s a b c hr hs => h r a b hr s a c hs rfl
    · rintro h r a b hr s d c hs rfl
      exact h r s a b c hr hs

theorem WNum.checked (ht : WNum Γ t) (k : Constants Γ)
    {P : ∀ m, Γ.X m → m.R.Word → m.R.Word → m.R.Word → Prop}
    (hP : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {r a b : WFun Δ}, WNum Δ r → WNum Δ a → WNum Δ b →
        Pred Δ (fun m x => P m (ρ m x) (r m x) (a m x) (b m x))) :
    Pred Γ (fun m x => (m.R.stream m.ind).checked (P m x) (t m x)) :=
  (ht.breakAt k).and ((ht.uniqueKeys k).and (ht.allRows k hP))

end SIT.UniformB
