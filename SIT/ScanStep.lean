import SIT.ScanRun
import SIT.ScanSizeDef
import SIT.ScanTable

/-! One row of the counting certificate. The result word consists entirely of ticks. -/
namespace SIT.Scan
open Param (Model)
variable {m : Model} {x y z a t k : m.R.Word} {H : Test}

open Classical in
noncomputable def flag (m : Model) (P : Prop) : m.R.Word :=
  if P then m.R.word [.tick] else (m.R.stream m.ind).empty

def extra (H : Test) (a : m.R.Word) := One a ∧ H m a

noncomputable def combine (H : Test) (y a t : m.R.Word) :=
  ((t ⋄ t) ⋄ flag m (carry y)) ⋄ flag m (extra H a)

def stepOf (H : Test) : Step := fun m x k y t =>
  x ≠ (m.R.stream m.ind).empty ∧ ∃ a : m.R.Word, m.M.le a.scale x.scale ∧
    Half H x y a ∧ k = combine H y a t

abbrev binary := stepOf high

theorem zero_join (hx : x.raw = m.R.emb 0) (hy : y.raw = m.R.emb 0) :
    (x ⋄ y).raw = m.R.emb 0 := by
  change m.R.addFn x.raw (m.R.mulFn x.scale y.raw) = _
  rw [hx,hy,m.R.mul_zero,m.R.add_zero]

theorem zero_flag (P : Prop) : (flag m P).raw = m.R.emb 0 := by
  unfold flag; split <;> rfl

theorem zero_combine (H : Test) (y a : m.R.Word) (ht : t.raw = m.R.emb 0) :
    (combine H y a t).raw = m.R.emb 0 :=
  zero_join (zero_join (zero_join ht ht) (zero_flag _)) (zero_flag _)

theorem flag_bound (m : Model) (P : Prop) : m.M.le (flag m P).scale (m.R.emb 16) := by
  unfold flag; split
  · exact m.R.refl _
  · exact (m.R.le 1 16).mpr (by decide)

theorem small_combine (hx : x ≠ (m.R.stream m.ind).empty) (h : Half H x y a)
    (ht : Small y t) : Small x (combine H y a t) := by
  obtain ⟨z,e,ha,hz⟩ := h.split
  refine small_step (d := flag m (extra H a)) hx hz.1 e ha ht rfl (flag_bound m (carry y)) ?_ ?_
  · intro hy; rw [hy,flag,if_neg carry_empty]; rfl
  · unfold flag; split
    · next he => rw [show a.scale = m.R.emb 16 from he.1]; exact m.R.refl _
    · exact (m.R.one_le_iff _).mpr a.scale_ne

end SIT.Scan

namespace SIT.UniformB
open Scan
open Param (Ctx WFun Model Rel)
variable {Γ : Ctx} {H : Test} {x y z a t k : WFun Γ}

theorem WNum.flag (hx : WNum Γ x) (c : Constants Γ) {P : Rel Γ} (hP : Pred Γ P) :
    Pred Γ (fun m i => x m i = Scan.flag m (P m i)) := by
  have h : WNum Γ (fun m _ => m.R.word [.tick]) := ⟨c.sixteen,c.zero⟩
  refine ((hP.and (hx.eq h)).or (hP.neg.and (hx.eq c.empty))).congr ?_
  intro m i
  by_cases e : P m i <;> simp [Scan.flag,e]

theorem WNum.combine (hk : WNum Γ k) (hy : WNum Γ y) (ha : WNum Γ a)
    (ht : WNum Γ t) (c : Constants Γ) (hH : TestDef H) :
    Pred Γ (fun m i => k m i = Scan.combine H (y m i) (a m i) (t m i)) := by
  refine Pred.congr (hk.cut c (P := fun m i u d => d = Scan.flag m (extra H (a m i)) ∧
    ∃ v b, u = v ⋄ b ∧ b = Scan.flag m (Scan.carry (y m i)) ∧ v = t m i ⋄ t m i) ?_) ?_
  · intro Δ ρ e u d hu hd
    have ce := c.lift e
    refine (hd.flag ce (((ha.lift e).oneDigit ce).and (hH ce (ha.lift e)))).and ?_
    apply hu.cut ce
    intro Θ σ f v b hv hb
    have g := e.comp f
    exact (hb.flag (c.lift g) ((hy.lift g).carry (c.lift g))).and
      (hv.cat (ht.lift g) (ht.lift g))
  intro m i
  constructor
  · rintro ⟨u,d,e,rfl,v,b,rfl,rfl,rfl⟩; exact e
  · intro e; exact ⟨_,_,e,rfl,_,_,rfl,rfl,rfl⟩

theorem stepDef (hH : TestDef H) : StepDef (stepOf H) := by
  intro Γ x k y t c hx hk hy ht
  refine (hx.eq c.empty).neg.and ?_
  apply Pred.exWord c hx.scale
  intro Δ ρ e a ha
  exact ((hx.lift e).half (hy.lift e) ha (c.lift e) hH).and
    ((hk.lift e).combine (hy.lift e) ha (ht.lift e) (c.lift e) hH)

end SIT.UniformB
