import SIT.ScanStep

/-! Existence and correctness of the table in arbitrary models by bounded induction. -/
namespace SIT.Scan
open Param (Model)

def Correct (m : Model) (n : m.D) (x : m.R.Word) : Prop :=
  m.M.le (cap x) n → (m.R.stream m.ind).clean x →
    ∃ l, m.M.le l n ∧ cap x = l ∧ ∃ k : m.R.Word, m.M.le k.scale l ∧
      Count binary m l x k ∧ Small x k ∧
      ∀ t : m.R.Word, m.M.le t.scale n → Count binary m n x t → t = k

end SIT.Scan
namespace SIT.UniformB
open Scan
open Param (Ctx Fun WFun)

theorem correctDef {Γ : Ctx} {n : Fun Γ} {x : WFun Γ} (c : Constants Γ) (hn : Num Γ n)
    (hx : WNum Γ x) : Pred Γ (fun m i => Scan.Correct m (n m i) (x m i)) := by
  refine (hx.scanCapLe hn c).imp ((hx.clean c).imp ?_)
  apply Pred.bex hn
  intro Δ ρ e l hl
  refine (hl.scanCap (hx.lift e) (c.lift e)).and ?_
  apply Pred.exWord (c.lift e) hl
  intro Θ σ f k hk
  have g := e.comp f
  have cx := hx.lift g
  have cc := c.lift g
  refine (cx.count hk (hl.lift f) cc (stepDef highDef)).and ((cx.scanSmall hk cc).and ?_)
  apply Pred.allWord cc (hn.lift g)
  intro Ω τ u t ht
  exact ((cx.lift u).count ht (hn.lift (g.comp u)) (cc.lift u) (stepDef highDef)).imp
    (ht.eq (hk.lift u))

end SIT.UniformB
namespace SIT.Scan
open UniformB
open Param (Model)
variable {m : Model} {x y z a t k : m.R.Word} {n : m.D} {H : Test}

theorem correct (m : Model) (n : m.D) : ∀ x : m.R.Word, m.M.le x.scale n → Correct m n x := by
  apply wordInduction (P := Correct) correctDef
  intro x _ ih hc hx
  by_cases e : x = (m.R.stream m.ind).empty
  · subst x
    have h := Count.empty binary m
    rw [← cap_empty] at h
    refine ⟨_,hc,rfl,_,h.bounds.2,h,.inl ⟨rfl,rfl⟩,?_⟩
    intro t _ ht
    rcases ht.out.2.2 with ⟨_,he⟩ | ⟨y,u,hs,_⟩
    · exact he
    · exact (hs.1 rfl).elim
  obtain ⟨y,a,h,hy,hu⟩ := run highDef x
  obtain ⟨_,_,rfl,t,_,ht,hs,huniq⟩ :=
    ih y (h.short e) (m.R.trans (cap_mono h.bounds.1) hc) hy
  have sm := small_combine e h hs
  have step : binary m x (combine high y a t) y t := ⟨e,a,h.bounds.2,h,rfl⟩
  have hnew := (ht.snoc hx (zero_combine _ _ _ ht.out.2.1) step).mono (cap_step e h.le.1 sm)
  refine ⟨_,hc,rfl,_,hnew.bounds.2,hnew,sm,?_⟩
  intro k _ hk
  rcases hk.out.2.2 with ⟨e',_⟩ | ⟨v,b,⟨_,d,_,hv,rfl⟩,hb⟩
  · exact (e e').elim
  obtain ⟨rfl,rfl⟩ := hu v d hv
  rw [huniq b hb.bounds.2 hb]

theorem binary_total (hx : (m.R.stream m.ind).clean x) :
    ∃ k, Count binary m (cap x) x k ∧ Small x k := by
  obtain ⟨_,_,rfl,k,_,h,s,_⟩ := correct m _ x (scale_le_cap x) (m.R.refl _) hx
  exact ⟨k,h,s⟩

theorem binary_unique {n' : m.D} (h : Count binary m n x k) (h' : Count binary m n' x t) :
    k = t := by
  let u := m.R.addFn n n'
  let b := m.R.addFn (cap x) u
  have le : m.M.le (cap x) b := m.R.le_add_right _ _
  have f := h.mono (m.R.trans (m.R.le_add_right n n') (m.R.le_add_left u (cap x)))
  have g := h'.mono (m.R.trans (m.R.le_add_left n' n) (m.R.le_add_left u (cap x)))
  obtain ⟨_,_,_,_,_,_,_,hu⟩ := correct m b x (m.R.trans (scale_le_cap x) le) le h.out.1
  exact (hu k f.bounds.2 f).trans (hu t g.bounds.2 g).symm

def Value (H : Test) (m : Model) (n : m.D) (x k : m.R.Word) :=
  ∃ y : m.R.Word, m.M.le y.scale n ∧ ∃ t : m.R.Word, m.M.le t.scale n ∧
    Count binary m n y t ∧ ∃ a : m.R.Word, m.M.le a.scale x.scale ∧
      Half H x y a ∧ k = combine H y a t

theorem value_total (H : Test) (hH : TestDef H) (x : m.R.Word) :
    ∃ k, Value H m (cap x) x k := by
  obtain ⟨y,a,h,hy,_⟩ := run hH x
  obtain ⟨t,ht,_⟩ := binary_total hy
  have g := ht.mono (cap_mono h.bounds.1)
  exact ⟨_,y,g.bounds.1,t,g.bounds.2,g,a,h.bounds.2,h,rfl⟩

noncomputable def tally (H : Test) (hH : TestDef H) (x : m.R.Word) :=
  Classical.choose (value_total H hH x)

theorem tally_spec (H : Test) (hH : TestDef H) (x : m.R.Word) :
    Value H m (cap x) x (tally H hH x) :=
  Classical.choose_spec (value_total H hH x)

theorem Half.unique {v b : m.R.Word} (h : Half H x y a) (g : Half H x v b)
    (hH : TestDef H) : y = v ∧ a = b := by
  obtain ⟨_,_,_,_,hu⟩ := run hH x
  exact ⟨(hu _ _ h).1.trans (hu _ _ g).1.symm,(hu _ _ h).2.trans (hu _ _ g).2.symm⟩

theorem tally_eval (hH : TestDef H) (h : Half H x y a) (g : Count binary m n y t) :
    tally H hH x = combine H y a t := by
  obtain ⟨v,_,b,_,hb,d,_,hv,e⟩ := tally_spec H hH x
  obtain ⟨rfl,rfl⟩ := hv.unique h hH
  rw [e,binary_unique hb g]

theorem not_one_empty (m : Model) : ¬One (m.R.stream m.ind).empty :=
  fun h => h.ne rfl

theorem tally_nil (H : Test) (hH : TestDef H) (m : Model) :
    tally H hH (m.R.stream m.ind).empty = (m.R.stream m.ind).empty := by
  rw [tally_eval hH (.inl ⟨rfl,even_nil H m⟩) (Count.empty _ m)]
  simp only [combine,flag,carry_empty,extra,not_one_empty,false_and,if_false,rightId]

theorem binary_tally (hx : (m.R.stream m.ind).clean x) :
    Count binary m (cap x) x (tally high highDef x) := by
  obtain ⟨t,ht,_⟩ := binary_total hx
  rcases ht.out.2.2 with ⟨rfl,rfl⟩ | ⟨y,v,⟨_,a,_,h,rfl⟩,g⟩
  · rw [tally_nil]; exact ht
  · rw [tally_eval highDef h g]; exact ht

theorem Half.clean (h : Half H x y a) (hH : TestDef H) : (m.R.stream m.ind).clean y := by
  obtain ⟨v,b,g,hv,_⟩ := run hH x
  rw [(h.unique g hH).1]; exact hv

theorem Half.tally (h : Half H x y a) (hH : TestDef H) :
    Scan.tally H hH x = combine H y a (Scan.tally high highDef y) :=
  tally_eval hH h (binary_tally (h.clean hH))

theorem tally_small (H : Test) (hH : TestDef H) (x : m.R.Word) :
    Small x (tally H hH x) := by
  by_cases e : x = (m.R.stream m.ind).empty
  · exact .inl ⟨e,by rw [e,tally_nil]⟩
  obtain ⟨y,a,h,hy,_⟩ := run hH x
  obtain ⟨t,ht,hs⟩ := binary_total hy
  rw [tally_eval hH h ht]
  exact small_combine e h hs

theorem value_iff (hH : TestDef H) (hc : m.M.le (cap x) n) :
    Value H m n x k ↔ tally H hH x = k := by
  constructor
  · rintro ⟨y,_,t,_,ht,a,_,h,rfl⟩; exact tally_eval hH h ht
  rintro rfl
  obtain ⟨y,hy,t,ht,h,g⟩ := tally_spec H hH x
  exact ⟨y,m.R.trans hy hc,t,m.R.trans ht hc,h.mono hc,g⟩

end SIT.Scan

namespace SIT.UniformB
open Scan
open Param (Ctx WFun Fun)
variable {Γ : Ctx} {H : Test} {x k : WFun Γ} {n : Fun Γ}

theorem WNum.value (hx : WNum Γ x) (hk : WNum Γ k) (hn : Num Γ n)
    (c : Constants Γ) (hH : TestDef H) :
    Pred Γ (fun m i => Value H m (n m i) (x m i) (k m i)) := by
  apply Pred.exWord2 c hn
  intro Δ ρ e y t hy ht
  refine (hy.count ht (hn.lift e) (c.lift e) (stepDef highDef)).and ?_
  apply Pred.exWord (c.lift e) (hx.scale.lift e)
  intro Θ σ f a ha
  have g := e.comp f
  exact ((hx.lift g).half (hy.lift f) ha (c.lift g) hH).and
    ((hk.lift g).combine (hy.lift f) ha (ht.lift f) (c.lift g) hH)

theorem WNum.tally (hx : WNum Γ x) (hk : WNum Γ k) (hn : Num Γ n)
    (c : Constants Γ) (hH : TestDef H) :
    Pred Γ (fun m i => (m.R.stream m.ind).clean (x m i) ∧ m.M.le (cap (x m i)) (n m i) ∧
      Scan.tally H hH (x m i) = k m i) := by
  refine (hx.clean c).and (((hx.scanCapLe hn c).and (hx.value hk hn c hH)).congr ?_)
  intro m i
  exact ⟨fun h => ⟨h.1,(value_iff hH h.1).mp h.2⟩,fun h => ⟨h.1,(value_iff hH h.1).mpr h.2⟩⟩

end SIT.UniformB
