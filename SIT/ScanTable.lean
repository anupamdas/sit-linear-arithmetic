import SIT.ScanCuts
import SIT.WordInduction
import SIT.ModelNames

/-!
# Bounded tables of cumulative counts

A row contains the unary count as a name, then the clean source word.
A noninitial row must refer to a predecessor in the strict prefix of
the table. The cap bounds the scale of the entire table. Extracting a
predecessor reuses the same table and never increases the cap.
-/

namespace SIT.Scan
open Semantics.RingOps
open Param (Model)

abbrev Step := ∀ m : Model, m.R.Word → m.R.Word → m.R.Word → m.R.Word → Prop

variable {m : Model} {x k y t p : m.R.Word} {n n' : m.D} {step : Step}

def row (x k : m.R.Word) := (k ⋄ m.R.word [.v]) ⋄ x

theorem row_name (hk : k.raw = m.R.emb 0) : (k ⋄ m.R.word [.v]).isName := by
  have h : k = m.R.ticks k := Word.ext rfl hk
  exact (congrArg (fun u => (u ⋄ m.R.word [.v]).isName) h).mpr (Word.longVar_name m.ind k)

theorem row_inj (hk : k.raw = m.R.emb 0) (ht : t.raw = m.R.emb 0)
    (he : row x k = row y t) : x = y ∧ k = t := by
  obtain ⟨h1,h2⟩ := Word.name_prefix m.ind (row_name hk) (row_name ht) he
  exact ⟨h2,(m.R.stream m.ind).rightCancel h1⟩

theorem row_bounds (x k : m.R.Word) :
    m.M.le x.scale (row x k).scale ∧ m.M.le k.scale (row x k).scale :=
  ⟨Word.right_le_cat_scale m.ind _ _, m.R.trans (Word.left_le_cat_scale m.ind _ _)
    (Word.left_le_cat_scale m.ind _ _)⟩

def seen (p x k : m.R.Word) : Prop :=
  (m.R.stream m.ind).clean x ∧ k.raw = m.R.emb 0 ∧
    (m.R.stream m.ind).member p (row x k)

theorem seen.bounds (h : seen p x k) :
    m.M.le x.scale p.scale ∧ m.M.le k.scale p.scale := by
  obtain ⟨_,hs⟩ := h.2.2
  have hl := (Word.segment_bounds m.ind hs).2
  exact ⟨m.R.trans (row_bounds x k).1 hl,m.R.trans (row_bounds x k).2 hl⟩

def rowOK (step : Step) (m : Model) (r a : m.R.Word) : Prop :=
  ∃ x k, a = row x k ∧ (m.R.stream m.ind).clean x ∧ k.raw = m.R.emb 0 ∧
    ((x = (m.R.stream m.ind).empty ∧ k = (m.R.stream m.ind).empty) ∨
      ∃ y t, step m x k y t ∧ seen r y t)

def Count (step : Step) (m : Model) (n : m.D) (x k : m.R.Word) : Prop :=
  ∃ p : m.R.Word, m.M.le p.scale n ∧
    (m.R.stream m.ind).good (rowOK step m) p ∧ seen p x k

theorem Count.out (h : Count step m n x k) :
    (m.R.stream m.ind).clean x ∧ k.raw = m.R.emb 0 ∧
    ((x = (m.R.stream m.ind).empty ∧ k = (m.R.stream m.ind).empty) ∨
      ∃ y t, step m x k y t ∧ Count step m n y t) := by
  obtain ⟨p,hp,hg,hx,hk,r,hr⟩ := h
  obtain ⟨u,v,he,_,hv,base⟩ := hg.2 _ _ hr
  obtain ⟨rfl,rfl⟩ := row_inj hk hv he
  refine ⟨hx,hk,?_⟩
  rcases base with h|⟨y,t,hs,hy,ht,hm⟩
  · exact Or.inl h
  refine Or.inr ⟨y,t,hs,p,hp,hg,hy,ht,?_⟩
  obtain ⟨_,_,w,rfl⟩ := hr
  exact (m.R.stream m.ind).member_left ((m.R.stream m.ind).member_left
    ((m.R.stream m.ind).member_left hm))

theorem Count.mono (h : Count step m n x k) (le : m.M.le n n') : Count step m n' x k := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,m.R.trans hp le,h⟩

private theorem add_row (hg : (m.R.stream m.ind).good (rowOK step m) p)
    (hx : (m.R.stream m.ind).clean x) (hk : k.raw = m.R.emb 0)
    (hs : rowOK step m p (row x k)) :
    Count step m ((p ⋄ row x k) ⋄ (m.R.stream m.ind).sep).scale x k := by
  let S := m.R.stream m.ind
  have hc := S.clean_cat ((row_name hk).clean m.ind) hx
  exact ⟨_,m.R.refl _,S.good_snoc hg hc hs,hx,hk,p,hg.1,hc,S.empty,(S.rightId _).symm⟩

theorem Count.snoc (h : Count step m n y t) (hx : (m.R.stream m.ind).clean x)
    (hk : k.raw = m.R.emb 0) (hs : step m x k y t) :
    Count step m (m.R.mulFn (m.R.mulFn (m.R.mulFn (m.R.mulFn n k.scale)
      (m.R.emb 16)) x.scale) (m.R.emb 16)) x k := by
  obtain ⟨p,hp,hg,old⟩ := h
  apply (add_row hg hx hk ⟨x,k,rfl,hx,hk,Or.inr ⟨y,t,hs,old⟩⟩).mono
  change m.M.le (m.R.mulFn (m.R.mulFn p.scale (m.R.mulFn
    (m.R.mulFn k.scale (m.R.emb 16)) x.scale)) (m.R.emb 16)) _
  rw [← m.R.mul_assoc p.scale, ← m.R.mul_assoc p.scale]
  exact m.R.mul_le_mul_right _ (m.R.mul_le_mul_right _
    (m.R.mul_le_mul_right _ (m.R.mul_le_mul_right _ hp)))

theorem Count.empty (step : Step) (m : Model) :
    Count step m (m.R.emb 256) (m.R.stream m.ind).empty (m.R.stream m.ind).empty := by
  let S := m.R.stream m.ind
  apply (add_row (step := step) S.good_empty S.clean_empty rfl
    ⟨_,_,rfl,S.clean_empty,rfl,Or.inl ⟨rfl,rfl⟩⟩).mono
  rw [row,leftId,leftId,rightId,scaleJoin]
  change m.M.le (m.R.mulFn (m.R.emb 16) (m.R.emb 16)) _
  rw [m.R.mul_emb]
  exact m.R.refl _

theorem Count.bounds (h : Count step m n x k) : m.M.le x.scale n ∧ m.M.le k.scale n := by
  obtain ⟨_,hp,_,s⟩ := h
  exact ⟨m.R.trans s.bounds.1 hp,m.R.trans s.bounds.2 hp⟩

end SIT.Scan

namespace SIT.UniformB
open Param (Model Ctx WFun Fun)
open Semantics.RingOps

def StepDef (step : Scan.Step) :=
  ∀ {Γ : Ctx} {x k y t : WFun Γ}, Constants Γ → WNum Γ x → WNum Γ k → WNum Γ y →
    WNum Γ t → Pred Γ (fun m i => step m (x m i) (k m i) (y m i) (t m i))

variable {Γ : Ctx} {x k a p : WFun Γ} {n : Fun Γ} {step : Scan.Step}

theorem WNum.scanRow (ha : WNum Γ a) (hx : WNum Γ x) (hk : WNum Γ k)
    (c : Constants Γ) : Pred Γ (fun m i => a m i = Scan.row (x m i) (k m i)) := by
  refine Pred.congr (Pred.exWord c ha.scale
    (p := fun m i u => a m i = Scan.join u (x m i) ∧
      u = Scan.join (k m i) (m.R.word [.v])) ?_) ?_
  · intro Δ ρ e u hu
    have hv : WNum Δ (fun m _ => m.R.word [.v]) := ⟨c.sixteen.lift e,c.one.lift e⟩
    exact ((ha.lift e).cat hu (hx.lift e)).and (hu.cat (hk.lift e) hv)
  · intro m i
    constructor
    · rintro ⟨u,_,h,rfl⟩; exact h
    · intro h
      exact ⟨_,by rw [h]; exact Word.left_le_cat_scale m.ind _ _,h,rfl⟩

theorem WNum.scanSeen (hp : WNum Γ p) (hx : WNum Γ x) (hk : WNum Γ k)
    (c : Constants Γ) : Pred Γ (fun m i => Scan.seen (p m i) (x m i) (k m i)) := by
  refine (hx.clean c).and ((hk.raw.eq c.zero).and ?_)
  refine Pred.congr (Pred.exWord c hp.scale
    (p := fun m i u => (m.R.stream m.ind).member (p m i) u ∧
      u = Scan.row (x m i) (k m i)) ?_) ?_
  · intro Δ ρ e u hu
    exact ((hp.lift e).member hu (c.lift e)).and (hu.scanRow (hx.lift e) (hk.lift e) (c.lift e))
  · intro m i
    constructor
    · rintro ⟨u,_,h,rfl⟩; exact h
    · intro h
      obtain ⟨r,hr⟩ := h
      exact ⟨_,(Word.segment_bounds m.ind hr).2,⟨r,hr⟩,rfl⟩

private theorem WNum.scanPrev (hr : WNum Γ p) (hx : WNum Γ x) (hk : WNum Γ k)
    (c : Constants Γ) (hs : StepDef step) :
    Pred Γ (fun m i => ∃ y t, step m (x m i) (k m i) y t ∧ Scan.seen (p m i) y t) := by
  refine Pred.congr (Pred.exWord2 c hr.scale
    (q := fun m i y t => step m (x m i) (k m i) y t ∧ Scan.seen (p m i) y t) ?_) ?_
  · intro Δ ρ e y t hy ht
    exact (hs (c.lift e) (hx.lift e) (hk.lift e) hy ht).and
      ((hr.lift e).scanSeen hy ht (c.lift e))
  · intro m i
    constructor
    · rintro ⟨y,_,t,_,h⟩; exact ⟨y,t,h⟩
    · rintro ⟨y,t,h,hseen⟩
      exact ⟨y,hseen.bounds.1,t,hseen.bounds.2,h,hseen⟩

theorem WNum.scanOK (hr : WNum Γ p) (ha : WNum Γ a)
    (c : Constants Γ) (hs : StepDef step) :
    Pred Γ (fun m i => Scan.rowOK step m (p m i) (a m i)) := by
  refine Pred.congr (Pred.exWord2 c ha.scale
    (q := fun m i x k => a m i = Scan.row x k ∧
      (m.R.stream m.ind).clean x ∧ k.raw = m.R.emb 0 ∧
      ((x = (m.R.stream m.ind).empty ∧ k = (m.R.stream m.ind).empty) ∨
        ∃ y t, step m x k y t ∧ Scan.seen (p m i) y t)) ?_) ?_
  · intro Δ ρ e x k hx hk
    have d := c.lift e
    exact ((ha.lift e).scanRow hx hk d).and ((hx.clean d).and ((hk.raw.eq d.zero).and
      (((hx.eq d.empty).and (hk.eq d.empty)).or ((hr.lift e).scanPrev hx hk d hs))))
  · intro m i
    constructor
    · rintro ⟨x,_,k,_,h⟩; exact ⟨x,k,h⟩
    · rintro ⟨x,k,he,h⟩
      have b := Scan.row_bounds x k
      rw [← he] at b
      exact ⟨x,b.1,k,b.2,he,h⟩

theorem WNum.scanGood (hp : WNum Γ p) (c : Constants Γ) (hs : StepDef step) :
    Pred Γ (fun m i => (m.R.stream m.ind).good (Scan.rowOK step m) (p m i)) := by
  refine (hp.breakAt c).and ?_
  refine Pred.congr (Pred.allWord c hp.scale
    (q := fun m i r => ∀ a : m.R.Word, m.M.le a.scale (p m i).scale →
      (m.R.stream m.ind).segment (p m i) r a → Scan.rowOK step m r a) ?_) ?_
  · intro Δ ρ e r hr
    apply Pred.allWord (c.lift e) (hp.scale.lift e)
    intro Θ s f a ha
    have d := c.lift (e.comp f)
    exact ((hp.lift (e.comp f)).segment (hr.lift f) ha d).imp
      ((hr.lift f).scanOK ha d hs)
  · intro m i
    exact ⟨fun h r a z => h r (Word.segment_bounds m.ind z).1 a (Word.segment_bounds m.ind z).2 z,
      fun h r _ a _ => h r a⟩

/-- Uniform bounded definition of table-based counts. Every word
quantifier outside the step test is bounded by a table or row scale,
and the table scale is bounded by the supplied parameter. -/
theorem WNum.count (hx : WNum Γ x) (hk : WNum Γ k) (hn : Num Γ n)
    (c : Constants Γ) (hs : StepDef step) :
    Pred Γ (fun m i => Scan.Count step m (n m i) (x m i) (k m i)) := by
  apply Pred.exWord c hn
  intro Δ ρ e p hp
  exact (hp.scanGood (c.lift e) hs).and (hp.scanSeen (hx.lift e) (hk.lift e) (c.lift e))

end SIT.UniformB
