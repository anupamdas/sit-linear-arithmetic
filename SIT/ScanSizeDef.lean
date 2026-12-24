import SIT.ScanSize

/-!
# Bounded graphs for count table sizes

The square bound in Small is tested by division of radix places.
Every witness is bounded by the scale of an input, even if there is no
separate parameter for the square. Intermediates in the fixed polynomial
for the table cap are bounded by its output.
-/
namespace SIT.Scan
open Param (Model)
open Semantics.RingOps
variable {m : Model} {x k : m.R.Word}

private theorem radial_le (u : m.D) :
    m.M.le k.scale (m.R.mulFn u x.scale) ↔
      (m.M.le k.scale x.scale ∧ m.M.le (m.R.emb 1) u) ∨
      ∃ q, m.M.le q k.scale ∧ m.R.mulFn x.scale q = k.scale ∧ m.M.le q u := by
  constructor
  · intro h
    rcases m.R.total k.scale x.scale with le|le
    · refine Or.inl ⟨le,(m.R.one_le_iff _).mpr ?_⟩
      intro e
      rw [e,m.R.zero_mul] at h
      exact k.scale_ne ((m.R.le_zero_iff _).mp h)
    · obtain ⟨q,hq,eq⟩ := m.R.radix_split m.ind x.radix k.radix le
      refine Or.inr ⟨q,?_,eq,?_⟩
      · rw [← eq]
        exact m.R.le_mul_of_pos_left _ ((m.R.pos_iff _).mpr x.scale_ne)
      · rw [← eq,m.R.mul_comm u] at h
        exact (m.R.mul_le_left _ _ _ x.scale_ne).mp h
  · rintro (⟨le,hu⟩|⟨q,_,e,hq⟩)
    · exact m.R.trans le (m.R.le_mul_of_pos_left _
        ((m.R.pos_iff _).mpr ((m.R.one_le_iff _).mp hu)))
    · rw [← e,m.R.mul_comm u]
      exact m.R.mul_le_mul_left _ hq

theorem small_iff :
    Small x k ↔
      (x = (m.R.stream m.ind).empty ∧ k = (m.R.stream m.ind).empty) ∨
      ∃ u, m.M.le u x.scale ∧ m.R.mulFn u (m.R.emb 16) = x.scale ∧
       ((m.M.le k.scale x.scale ∧ m.M.le (m.R.emb 1) u) ∨
        ∃ q, m.M.le q k.scale ∧ m.R.mulFn x.scale q = k.scale ∧ m.M.le q u) := by
  have h16 : m.R.emb 16 ≠ m.R.emb 0 := (m.R.word [.v]).scale_ne
  have key (u : m.D) (e : m.R.mulFn u (m.R.emb 16) = x.scale) :
      m.M.le (m.R.mulFn k.scale (m.R.emb 16)) (sq x) ↔
      m.M.le k.scale (m.R.mulFn u x.scale) := by
    rw [← m.R.mul_le k.scale _ _ h16, m.R.mul_assoc u,m.R.mul_comm x.scale (m.R.emb 16),
      ← m.R.mul_assoc u,e]
    rfl
  refine or_congr Iff.rfl ?_
  constructor
  · intro h
    have ne : x ≠ (m.R.stream m.ind).empty := by
      intro he
      rw [he,sq_empty] at h
      exact (m.R.lt_emb 1 16).mpr (by decide) (m.R.trans
        (m.R.le_mul_of_pos_left _ ((m.R.pos_iff _).mpr k.scale_ne)) h)
    obtain ⟨p,a,e,ha⟩ := last ne
    have eq : m.R.mulFn p.scale (m.R.emb 16) = x.scale := by
      rw [e,scaleJoin,show a.scale = _ from ha]
    exact ⟨p.scale,by rw [e];exact Word.left_le_cat_scale m.ind _ _,eq,
      (radial_le _).mp ((key _ eq).mp h)⟩
  · rintro ⟨u,_,e,h⟩
    exact (key _ e).mpr ((radial_le _).mpr h)

theorem power_pos (x : m.R.Word) (n : Nat) : m.R.LT (m.R.emb 0) (power m x.scale n) := by
  induction n with
  | zero => exact m.R.one_pos
  | succ n ih => exact m.R.mul_pos ih ((m.R.pos_iff _).mpr x.scale_ne)

theorem cap_iff (x : m.R.Word) (t : m.D) :
    cap x = t ↔ ∃ a, m.M.le a t ∧ m.R.mulFn (m.R.emb 16) (m.R.emb 16) = a ∧
      ∃ u, m.M.le u t ∧ power m x.scale 12 = u ∧ m.R.mulFn a u = t := by
  have h16 : m.R.mulFn (m.R.emb 16) (m.R.emb 16) = m.R.emb 256 := m.R.mul_emb _ _
  constructor
  · rintro rfl
    exact ⟨_,m.R.le_mul_of_pos_right _ (power_pos x 12),h16,_,
      m.R.le_mul_of_pos_left _ ((m.R.lt_emb 0 256).mpr (by decide)),rfl,rfl⟩
  · rintro ⟨a,_,rfl,u,_,rfl,e⟩
    rw [h16] at e
    exact e

end SIT.Scan

namespace SIT.UniformB
open Param (Ctx WFun Fun)
variable {Γ : Ctx} {x k : WFun Γ} {n : Fun Γ}

theorem WNum.scanSmall (hx : WNum Γ x) (hk : WNum Γ k) (c : Constants Γ) :
    Pred Γ (fun m i => Scan.Small (x m i) (k m i)) := by
  simp only [Scan.small_iff]
  refine ((hx.eq c.empty).and (hk.eq c.empty)).or ?_
  apply Pred.bex hx.scale
  intro Δ r e u hu
  refine (hu.mul (c.sixteen.lift e) (hx.scale.lift e)).and ?_
  refine (((hk.scale.lift e).le (hx.scale.lift e)).and ((c.one.lift e).le hu)).or ?_
  apply Pred.bex (hk.scale.lift e)
  intro Θ s f q hq
  exact ((hx.scale.lift (e.comp f)).mul hq (hk.scale.lift (e.comp f))).and
    (hq.le (hu.lift f))

theorem Num.scanPower (hn : Num Γ n) (hx : WNum Γ x) (c : Constants Γ) (d : Nat) :
    Pred Γ (fun m i => Scan.power m (x m i).scale d = n m i) := by
  induction d generalizing Γ with
  | zero => exact c.one.eq hn
  | succ d ih =>
    refine Pred.congr (Pred.bex hn
      (p := fun m i u => Scan.power m (x m i).scale d = u ∧
        m.R.mulFn u (x m i).scale = n m i) ?_) ?_
    · intro Δ r e u hu
      exact (ih hu (hx.lift e) (c.lift e)).and (hu.mul (hx.scale.lift e) (hn.lift e))
    · intro m i
      constructor
      · rintro ⟨_,_,rfl,h⟩
        exact h
      · intro h
        refine ⟨_,?_,rfl,h⟩
        rw [← h]
        exact m.R.le_mul_of_pos_right _ ((m.R.pos_iff _).mpr (x m i).scale_ne)

theorem Num.scanCap (hn : Num Γ n) (hx : WNum Γ x) (c : Constants Γ) :
    Pred Γ (fun m i => Scan.cap (x m i) = n m i) := by
  simp only [Scan.cap_iff]
  apply Pred.bex hn
  intro Δ r e a ha
  refine ((c.sixteen.lift e).mul (c.sixteen.lift e) ha).and ?_
  apply Pred.bex (hn.lift e)
  intro Θ s f u hu
  exact (hu.scanPower (hx.lift (e.comp f)) (c.lift (e.comp f)) 12).and
    ((ha.lift f).mul hu (hn.lift (e.comp f)))

end SIT.UniformB

namespace SIT.Scan
open Param (Model)
variable {m : Model}

theorem power_le_power (x : m.R.Word) {n k : Nat} (h : n ≤ k) :
    m.M.le (power m x.scale n) (power m x.scale k) := by
  induction h with
  | refl => exact m.R.refl _
  | step _ ih =>
    exact m.R.trans ih (m.R.le_mul_of_pos_right _ ((m.R.pos_iff _).mpr x.scale_ne))

theorem sq_le_cap (x : m.R.Word) : m.M.le (sq x) (cap x) := by
  have h := power_le_power x (show 2 ≤ 12 by decide)
  have e : power m x.scale 2 = sq x := by rw [power,power,power,m.R.one_mul];rfl
  rw [e] at h
  exact m.R.trans h (m.R.le_mul_of_pos_left _ ((m.R.lt_emb 0 256).mpr (by decide)))

theorem scale_le_cap (x : m.R.Word) : m.M.le x.scale (cap x) :=
  m.R.trans (m.R.le_mul_of_pos_right _ ((m.R.pos_iff _).mpr x.scale_ne)) (sq_le_cap x)

theorem power_add (m : Model) (v : m.D) (n k : Nat) :
    power m v (n+k) = m.R.mulFn (power m v n) (power m v k) := by
  induction k with
  | zero => rw [Nat.add_zero,power,m.R.mul_one]
  | succ k ih => rw [Nat.add_succ,power,ih,m.R.mul_assoc];rfl

theorem power_emb (m : Model) (n k : Nat) : power m (m.R.emb n) k = m.R.emb (n^k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [power,ih,m.R.mul_emb,Nat.pow_succ]

/-- Uniform polynomial bound for the entire table, expressed in the input code. -/
theorem cap_polynomial (x : m.R.Word) :
    m.M.le (cap x) (power m (m.R.addFn x.code (m.R.emb 2)) 20) := by
  rw [show 20 = 8 + 12 from rfl,power_add]
  apply m.R.mul_le_mul
  · have h := power_mono (m := m) (m.R.le_add_left (m.R.emb 2) x.code) 8
    rw [power_emb] at h
    exact h
  · exact power_mono (m.R.trans x.scale_le_code (m.R.le_add_right _ _)) _

end SIT.Scan

namespace SIT.UniformB
open Param (Ctx WFun Fun)
variable {Γ : Ctx} {x : WFun Γ} {n : Fun Γ}

theorem WNum.scanCapLe (hx : WNum Γ x) (hn : Num Γ n) (c : Constants Γ) :
    Pred Γ (fun m i => m.M.le (Scan.cap (x m i)) (n m i)) := by
  refine Pred.congr (Pred.bex hn (p := fun m i t => Scan.cap (x m i) = t) ?_) ?_
  · intro Δ r e t ht
    exact ht.scanCap (hx.lift e) (c.lift e)
  · intro m i
    exact ⟨fun ⟨_,h,e⟩ => e.symm ▸ h,fun h => ⟨_,h,rfl⟩⟩

end SIT.UniformB

namespace SIT.Param
variable {Γ : Ctx} {x : WFun Γ}

theorem WNum.scanPower (hx : WNum Γ x) (n : Nat) :
    Num Γ (fun m i => Scan.power m (x m i).scale n) := by
  induction n with
  | zero => exact Num.const _ _
  | succ n ih => exact ih.mul hx.scale

theorem WNum.scanCap (hx : WNum Γ x) : Num Γ (fun m i => Scan.cap (x m i)) :=
  (Num.const Γ 256).mul (hx.scanPower 12)

end SIT.Param
