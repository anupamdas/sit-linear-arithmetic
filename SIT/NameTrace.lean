import SIT.NameDigits
import SIT.ScanSizeDef
import SIT.ScanTable
import SIT.UniformPatterns

/-!
# Constructing binary descriptions of arbitrary unary names

A row of the trace consists of the unary variable name k⋄[v] and
one word of accumulated syntax. Reading the index backwards removes
its low binary digit. In the forward direction one fixed fragment is
prepended to the syntax for each digit. There is no table of addresses.
-/
namespace SIT.NameTrace
open Scan Semantics.RingOps
open Param (Model)

structure Fragments where
  part : Bool → List Words.Tok
  clean : ∀ (m : Model) b, (m.R.stream m.ind).clean (m.R.word (part b))

def Fragments.width (F : Fragments) := max (F.part false).length (F.part true).length

variable {m : Model} {x y k t u v : m.R.Word} {b c : Bool} {F : Fragments}

def Half (b : Bool) (t k : m.R.Word) : Prop :=
  k ≠ (m.R.stream m.ind).empty ∧
    (if b then m.R.mulFn (sq t) (m.R.emb 16) else sq t) = k.scale

theorem Half.digit (h : Half b t k) :
    Word.digitName b (m.R.longVar m.ind t) (m.R.longVar m.ind k) := by
  refine ⟨Word.longVar_name ..,Word.longVar_name ..,?_⟩
  rw [Word.longVar_raw,Word.longVar_raw]
  have e := h.2
  cases b
  · change m.R.mulFn t.scale (m.R.longVar m.ind t).raw = _
    rw [Word.longVar_raw]
    exact e
  · change m.R.mulFn t.scale (m.R.mulFn t.scale (m.R.emb 16)) = _
    rw [← m.R.mul_assoc]
    exact e

theorem Half.sq_le (h : Half b t k) : m.M.le (sq t) k.scale := by
  rw [← h.2]
  split
  · exact m.R.le_mul_of_pos_right _ ((m.R.lt_emb 0 16).mpr (by decide))
  · exact m.R.refl _

theorem Half.lt (h : Half b t k) : m.R.LT t.scale k.scale := by
  have hn : m.R.longVar m.ind k ≠ m.R.word [.v] := by
    intro he
    apply h.1
    apply (Word.eq_empty _).mpr
    rw [← Word.longVar_raw m.ind,he]
    rfl
  have ht := h.digit.parent_lt m.ind hn
  rw [m.R.longVar_code,m.R.longVar_code,m.R.mul_lt _ _ _
    (show m.R.emb 17 ≠ m.R.emb 0 from fun e => absurd (m.R.inj e) (by decide))] at ht
  exact ht

theorem Half.unique (h : Half b t k) (f : Half c v k)
    (ht : t.raw = m.R.emb 0) (hv : v.raw = m.R.emb 0) : t = v ∧ b = c := by
  obtain ⟨e,g⟩ := h.digit.injective m.ind f.digit
  have es := congrArg Word.raw e
  rw [Word.longVar_raw,Word.longVar_raw] at es
  exact ⟨Word.ext es (ht.trans hv.symm),g⟩

theorem half_exists (h : k ≠ (m.R.stream m.ind).empty) :
    ∃ b, ∃ t : m.R.Word, t.raw = m.R.emb 0 ∧ Half b t k := by
  obtain ⟨q,hq,e⟩ := radix_half m (m.R.longVar m.ind k) (Word.longVar_name ..)
  rw [Word.longVar_raw] at e
  let t : m.R.Word := ⟨q,m.R.emb 0,hq,(m.R.pos_iff _).mpr hq.1.1⟩
  rcases e with e|e
  · exact ⟨false,t,rfl,h,e⟩
  · rw [← m.R.mul_assoc] at e
    exact ⟨true,t,rfl,h,e⟩

def step (F : Fragments) : Scan.Step :=
  fun m x k y t => ∃ b, Half b t k ∧ m.R.word (F.part b) ⋄ y = x

def Has (F : Fragments) (n : m.D) (k x : m.R.Word) := Count (step F) m n x k

open UniformB

theorem half_def {Γ : Param.Ctx} {k t : Param.WFun Γ} (d : Constants Γ)
    (hk : WNum Γ k) (ht : WNum Γ t) (b : Bool) :
    Pred Γ (fun m i => Half b (t m i) (k m i)) := by
  refine (hk.eq d.empty).neg.and ?_
  cases b
  · exact ht.scale.mul ht.scale hk.scale
  · refine Pred.congr (Pred.bex hk.scale
      (p := fun m i u => sq (t m i) = u ∧ m.R.mulFn u (m.R.emb 16) = (k m i).scale)
      ?_) ?_
    · intro Δ r e u hu
      exact ((ht.scale.lift e).mul (ht.scale.lift e) hu).and
        (hu.mul (d.sixteen.lift e) (hk.scale.lift e))
    · intro m i
      constructor
      · rintro ⟨_,_,rfl,h⟩
        exact h
      · intro h
        change m.R.mulFn (sq (t m i)) (m.R.emb 16) = (k m i).scale at h
        refine ⟨_,?_,rfl,h⟩
        rw [← h]
        exact m.R.le_mul_of_pos_right _ ((m.R.lt_emb 0 16).mpr (by decide))

theorem step_def (F : Fragments) : StepDef (step F) := by
  intro Γ x k y t d hx hk hy ht
  have alt (b : Bool) : Pred Γ (fun m i =>
      Half b (t m i) (k m i) ∧ m.R.word (F.part b) ⋄ y m i = x m i) :=
    (half_def d hk ht b).and
      ((WordGraph.cat d (WordGraph.word d (F.part b)) hy.graph).test
        (r := fun _ i => i) ⟨fun _ h => h,fun h => h⟩ hx)
  apply ((alt false).or (alt true)).congr
  intro m i
  constructor
  · exact fun h => h.elim (fun p => ⟨false,p⟩) (fun p => ⟨true,p⟩)
  · rintro ⟨b,h⟩
    cases b
    · exact .inl h
    · exact .inr h

theorem has_def {Γ : Param.Ctx} {k x : Param.WFun Γ} {n : Param.Fun Γ}
    (F : Fragments) (d : Constants Γ) (hn : Num Γ n) (hk : WNum Γ k) (hx : WNum Γ x) :
    Pred Γ (fun m i => Has F (n m i) (k m i) (x m i)) :=
  hx.count hk hn d (step_def F)

end SIT.NameTrace

namespace SIT.NameTrace
open Scan Semantics.RingOps
open Param (Model)
variable {m : Model} {x y k t : m.R.Word} {b : Bool} {F : Fragments}

def Fragments.degree (F : Fragments) := 2 * (F.width + 3)

def limit (F : Fragments) (k : m.R.Word) :=
  m.R.mulFn (m.R.emb 256) (power m k.scale F.degree)

theorem limit_empty (F : Fragments) (m : Model) :
    limit F (m.R.stream m.ind).empty = m.R.emb 256 := by
  change m.R.mulFn _ (power m (m.R.emb 1) F.degree) = _
  rw [power_one,m.R.mul_one]

theorem limit_mono (F : Fragments) (le : m.M.le t.scale k.scale) :
    m.M.le (limit F t) (limit F k) :=
  m.R.mul_le_mul_left _ (power_mono le _)

theorem le_limit (F : Fragments) (k : m.R.Word) {d : Nat} (hd : d ≤ F.degree) :
    m.M.le (power m k.scale d) (limit F k) :=
  m.R.trans (power_le_power k hd)
    (m.R.le_mul_of_pos_left _ ((m.R.lt_emb 0 256).mpr (by decide)))

theorem part_bound (F : Fragments) (b : Bool) (hk : k ≠ (m.R.stream m.ind).empty) :
    m.M.le (m.R.word (F.part b)).scale (power m k.scale F.width) := by
  have le : (F.part b).length ≤ F.width := by
    cases b
    · exact Nat.le_max_left ..
    · exact Nat.le_max_right ..
  have h := power_mono (m.R.radix_least k.radix (mt (Word.eq_empty _).mpr hk)) F.width
  rw [power_emb] at h
  exact m.R.trans ((m.R.le _ _).mpr (Nat.pow_le_pow_right (show 0 < 16 by decide) le)) h

theorem part_step (h : Half b t k) (hy : m.M.le y.scale (power m t.scale F.width)) :
    m.M.le (m.R.word (F.part b) ⋄ y).scale (power m k.scale F.width) := by
  rw [scaleJoin]
  by_cases ht : t = (m.R.stream m.ind).empty
  · rw [(Word.eq_empty _).mp ht,power_one] at hy
    have h' := m.R.mul_le_mul (part_bound F b h.1) hy
    rwa [m.R.mul_one] at h'
  have h' := m.R.mul_le_mul (part_bound F b ht) hy
  apply m.R.trans h'
  rw [← power_add,← Nat.two_mul,power_double]
  exact power_mono h.sq_le _

theorem limit_step (h : Half b t k) (hx : m.M.le x.scale (power m k.scale F.width)) :
    m.M.le (m.R.mulFn (m.R.mulFn (m.R.mulFn (m.R.mulFn
      (limit F t) k.scale) (m.R.emb 16)) x.scale) (m.R.emb 16)) (limit F k) := by
  have h16 := m.R.radix_least k.radix (mt (Word.eq_empty _).mpr h.1)
  have hp : m.M.le (limit F t) (m.R.mulFn (m.R.emb 256) (power m k.scale (F.width+3))) := by
    unfold limit Fragments.degree
    rw [power_double]
    exact m.R.mul_le_mul_left _ (power_mono h.sq_le _)
  apply m.R.trans (m.R.mul_le_mul (m.R.mul_le_mul
    (m.R.mul_le_mul (m.R.mul_le_mul hp (m.R.refl k.scale)) h16) hx) h16)
  have e : F.degree = (F.width+3+1+1+F.width)+1 := by unfold Fragments.degree; omega
  have pair : power m k.scale F.degree = m.R.mulFn (m.R.mulFn
      (m.R.mulFn (m.R.mulFn (power m k.scale (F.width + 3)) k.scale) k.scale)
      (power m k.scale F.width)) k.scale := by
    rw [e,show power m k.scale (F.width+3+1+1+F.width+1) =
      m.R.mulFn (power m k.scale (F.width+3+1+1+F.width)) k.scale from rfl,
      power_add m k.scale (F.width+3+1+1) F.width]
    rfl
  unfold limit
  rw [pair]
  simp only [m.R.mul_assoc]
  exact m.R.refl _

open UniformB

theorem limit_def {Γ : Param.Ctx} {k : Param.WFun Γ} {n : Param.Fun Γ}
    (F : Fragments) (c : Constants Γ) (hn : Num Γ n) (hk : WNum Γ k) :
    Pred Γ (fun m i => limit F (k m i) = n m i) := by
  refine Pred.congr (Pred.bex hn
    (p := fun m i a => m.R.mulFn (m.R.emb 16) (m.R.emb 16) = a ∧
      ∃ u, m.M.le u (n m i) ∧ power m (k m i).scale F.degree = u ∧
      m.R.mulFn a u = n m i) ?_) ?_
  · intro Δ r e a ha
    refine ((c.sixteen.lift e).mul (c.sixteen.lift e) ha).and ?_
    apply Pred.bex (hn.lift e)
    intro Θ s f u hu
    exact (hu.scanPower (hk.lift (e.comp f)) (c.lift (e.comp f)) F.degree).and
      ((ha.lift f).mul hu (hn.lift (e.comp f)))
  · intro m i
    have he : m.R.mulFn (m.R.emb 16) (m.R.emb 16) = m.R.emb 256 := m.R.mul_emb _ _
    constructor
    · rintro ⟨_,_,rfl,_,_,rfl,h⟩
      rw [he] at h
      exact h
    · intro h
      rw [← h]
      exact ⟨_,m.R.le_mul_of_pos_right _ (power_pos (k m i) _),he,
        _,le_limit F _ (Nat.le_refl _),rfl,rfl⟩

def Built (F : Fragments) (m : Model) (n : m.D) (k : m.R.Word) :=
  k.raw = m.R.emb 0 →
  ∀ a, m.M.le a n → limit F k = a →
    ∃ x : m.R.Word, m.M.le x.scale a ∧ Has F a k x ∧
      ∃ u, m.M.le u a ∧ power m k.scale F.width = u ∧ m.M.le x.scale u

theorem built_def (F : Fragments) {Γ : Param.Ctx} {n : Param.Fun Γ} {k : Param.WFun Γ}
    (c : Constants Γ) (hn : Num Γ n) (hk : WNum Γ k) :
    Pred Γ (fun m i => Built F m (n m i) (k m i)) := by
  refine (hk.raw.eq c.zero).imp ?_
  apply Pred.ball hn
  intro Δ r e a ha
  refine (limit_def F (c.lift e) ha (hk.lift e)).imp ?_
  apply Pred.exWord (c.lift e) ha
  intro Θ s f x hx
  refine (has_def F (c.lift (e.comp f)) (ha.lift f) (hk.lift (e.comp f)) hx).and ?_
  apply Pred.bex (ha.lift f)
  intro Ω ρ j u hu
  have d := (e.comp f).comp j
  exact (hu.scanPower (hk.lift d) (c.lift d) F.width).and ((hx.scale.lift j).le hu)

theorem build (F : Fragments) (hk : k.raw = m.R.emb 0) :
    ∃ x : m.R.Word, Has F (limit F k) k x ∧ m.M.le x.scale (power m k.scale F.width) := by
  have aux : ∀ v : m.R.Word, m.M.le v.scale (limit F k) → Built F m (limit F k) v := by
    apply wordInduction (P := Built F) (built_def F)
    intro v _ ih hv a ha e
    subst a
    have ret (x : m.R.Word) (hh : Has F (limit F v) v x)
        (hs : m.M.le x.scale (power m v.scale F.width)) :
        ∃ x : m.R.Word, m.M.le x.scale (limit F v) ∧ Has F (limit F v) v x ∧
          ∃ u, m.M.le u (limit F v) ∧ power m v.scale F.width = u ∧ m.M.le x.scale u :=
      ⟨x,Count.bounds hh |>.1,hh,_,le_limit F v (by unfold Fragments.degree; omega),rfl,hs⟩
    by_cases he : v = (m.R.stream m.ind).empty
    · subst v
      apply ret (m.R.stream m.ind).empty
      · rw [limit_empty]
        exact Count.empty _ _
      · change m.M.le (m.R.emb 1) (power m (m.R.emb 1) F.width)
        rw [power_one]
        exact m.R.refl _
    obtain ⟨b,t,ht,h⟩ := half_exists he
    obtain ⟨y,_,hy,u,_,rfl,huy⟩ := ih t h.lt ht (limit F t)
      (m.R.trans (limit_mono F (m.R.le_of_lt h.lt)) ha) rfl
    have hl := part_step h huy
    apply ret _ _ hl
    have hcl := (m.R.stream m.ind).clean_cat (F.clean m b) (Count.out hy).1
    exact (Count.snoc hy hcl hv ⟨b,h,rfl⟩).mono (limit_step h hl)
  have hl := le_limit F k (d := 1) (by unfold Fragments.degree;omega)
  rw [power,power,m.R.one_mul] at hl
  obtain ⟨x,_,h,u,_,rfl,he⟩ := aux k hl hk _ (m.R.refl _) rfl
  exact ⟨x,h,he⟩

end SIT.NameTrace

namespace SIT.NameTrace
open Scan UniformB Semantics.RingOps
open Param (Model)
variable {m : Model} {n l : m.D} {x y k t : m.R.Word} {b : Bool} {F : Fragments}

theorem Has.nil (h : Has F n (m.R.stream m.ind).empty x) : x = (m.R.stream m.ind).empty := by
  rcases (Count.out h).2.2 with he|⟨_,_,⟨_,f,_⟩,_⟩
  · exact he.1
  · exact (f.1 rfl).elim

theorem Has.back (h : Has F n k x) (hf : Half b t k) (ht : t.raw = m.R.emb 0) :
    ∃ y, Has F n t y ∧ m.R.word (F.part b) ⋄ y = x := by
  rcases (Count.out h).2.2 with he|⟨y,v,⟨c,hc,e⟩,hy⟩
  · exact (hf.1 he.2).elim
  obtain ⟨rfl,rfl⟩ := hf.unique hc ht (Count.out hy).2.1
  exact ⟨_,hy,e⟩

private def Unique (F : Fragments) (m : Model) (n : m.D) (k : m.R.Word) :=
  ∀ x y, Has F n k x → Has F n k y → x = y

private theorem unique_def (F : Fragments) {Γ : Param.Ctx} {n : Param.Fun Γ} {k : Param.WFun Γ}
    (c : Constants Γ) (hn : Num Γ n) (hk : WNum Γ k) :
    Pred Γ (fun m i => Unique F m (n m i) (k m i)) := by
  refine Pred.congr (Pred.allWord c hn
    (q := fun m i x => ∀ y : m.R.Word, m.M.le y.scale (n m i) →
      Has F (n m i) (k m i) x → Has F (n m i) (k m i) y → x = y) ?_) ?_
  · intro Δ r e x hx
    apply Pred.allWord (c.lift e) (hn.lift e)
    intro Θ s f y hy
    have g := e.comp f
    exact (has_def F (c.lift g) (hn.lift g) (hk.lift g) (hx.lift f)).imp
      ((has_def F (c.lift g) (hn.lift g) (hk.lift g) hy).imp ((hx.lift f).eq hy))
  · intro m i
    exact ⟨fun h x y a b => h x (Count.bounds a).1 y (Count.bounds b).1 a b,
      fun h x _ y _ => h x y⟩

theorem Has.unique (hx : Has F n k x) (hy : Has F l k y) : x = y := by
  have aux (p : m.D) : ∀ t : m.R.Word, m.M.le t.scale p → Unique F m p t := by
    apply wordInduction (P := Unique F) (unique_def F)
    intro t _ ih a d ha hd
    by_cases he : t = (m.R.stream m.ind).empty
    · subst t
      exact ha.nil.trans hd.nil.symm
    obtain ⟨b,v,hv,hb⟩ := half_exists he
    obtain ⟨r,hr,er⟩ := ha.back hb hv
    obtain ⟨s,hs,es⟩ := hd.back hb hv
    rw [← er,← es, ih v hb.lt _ _ hr hs]
  rcases m.R.total n l with h|h
  · exact aux l k (Count.bounds hy).2 _ _ (Count.mono hx h) hy
  · exact aux n k (Count.bounds hx).2 _ _ hx (Count.mono hy h)

/-- The unique constructed word is given by a bounded trace, for
arbitrary inputs. This notation does not choose the arithmetic test. -/
noncomputable def text (F : Fragments) (k : m.R.Word) : m.R.Word :=
  Classical.choose (build (m := m) (k := m.R.ticks k) F rfl)

theorem text_has (F : Fragments) (k : m.R.Word) :
    Has F (limit F k) (m.R.ticks k) (text F k) :=
  (Classical.choose_spec (build (m := m) (k := m.R.ticks k) F rfl)).1

theorem text_le (F : Fragments) (k : m.R.Word) :
    m.M.le (text F k).scale (power m k.scale F.width) :=
  (Classical.choose_spec (build (m := m) (k := m.R.ticks k) F rfl)).2

theorem text_clean (F : Fragments) (k : m.R.Word) :
    (m.R.stream m.ind).clean (text F k) :=
  (Count.out (text_has F k)).1

theorem text_empty (F : Fragments) (m : Model) :
    text F (m.R.stream m.ind).empty = (m.R.stream m.ind).empty :=
  Has.nil (F := F) (n := limit F (m.R.stream m.ind).empty) (text_has F _)

theorem text_step (F : Fragments) (h : Half b t k) :
    text F k = m.R.word (F.part b) ⋄ text F t := by
  have f : Half b (m.R.ticks t) (m.R.ticks k) := by
    refine ⟨?_,h.2⟩
    intro e
    exact h.1 ((Word.eq_empty k).mpr ((Word.eq_empty (m.R.ticks k)).mp e))
  obtain ⟨_,hy,he⟩ := (text_has F k).back f rfl
  rw [hy.unique (text_has F t)] at he
  exact he.symm

end SIT.NameTrace

namespace SIT.NameTrace
open Scan UniformB Semantics.RingOps
open Param (Model)
variable {m : Model} {n l : m.D} {x y v w : m.R.Word} {b : Bool} {F : Fragments}

/-- The graph takes a literal unary variable word as its input. -/
def Graph (F : Fragments) (n : m.D) (v x : m.R.Word) :=
  ∃ k, v = k ⋄ m.R.word [.v] ∧ Has F n k x

theorem graph_def {Γ : Param.Ctx} {v x : Param.WFun Γ} {n : Param.Fun Γ}
    (F : Fragments) (c : Constants Γ) (hn : Num Γ n) (hv : WNum Γ v) (hx : WNum Γ x) :
    Pred Γ (fun m i => Graph F (n m i) (v m i) (x m i)) := by
  refine Pred.congr (Pred.exWord c hv.scale
    (p := fun m i k => v m i = k ⋄ m.R.word [.v] ∧ Has F (n m i) k (x m i)) ?_) ?_
  · intro Δ r e k hk
    have d : WNum Δ (fun m _ => m.R.word [.v]) := ⟨c.sixteen.lift e,c.one.lift e⟩
    exact ((hv.lift e).cat hk d).and (has_def F (c.lift e) (hn.lift e) hk (hx.lift e))
  · intro m i
    exact ⟨fun ⟨k,_,h⟩ => ⟨k,h⟩,
      fun ⟨k,e,h⟩ => ⟨k,by rw [e]; exact Word.left_le_cat_scale m.ind _ _,e,h⟩⟩

theorem Graph.unique (h : Graph F n v x) (f : Graph F l v y) : x = y := by
  obtain ⟨k,e,hk⟩ := h
  obtain ⟨t,u,ht⟩ := f
  obtain rfl := (m.R.stream m.ind).rightCancel (e.symm.trans u)
  exact hk.unique ht

theorem Graph.mono (h : Graph F n v x) (hl : m.M.le n l) : Graph F l v x := by
  obtain ⟨k,e,hk⟩ := h
  exact ⟨k,e,Count.mono hk hl⟩

theorem Graph.of_text (F : Fragments) (k : m.R.Word) :
    Graph F (limit F k) (m.R.longVar m.ind k) (text F k) :=
  ⟨_,rfl,text_has F k⟩

theorem Graph.out (h : Graph F n v x) :
    v.isName ∧ (m.R.stream m.ind).clean x ∧ m.M.le x.scale (power m v.raw F.width) := by
  obtain ⟨k,e,hk⟩ := h
  have hr := (Count.out hk).2.1
  have eq : k = m.R.ticks k := Word.ext rfl hr
  have he : v = m.R.longVar m.ind k := e.trans
    (congrArg (fun u => u ⋄ m.R.word [.v]) eq)
  have hu : x = text F k := Graph.unique ⟨k,e,hk⟩ (he.symm ▸ Graph.of_text F k)
  rw [he,hu,Word.longVar_raw]
  exact ⟨Word.longVar_name ..,text_clean F k,text_le F k⟩

theorem Graph.total (F : Fragments) (h : v.isName) :
    ∃ x, Graph F (limit F v) v x := by
  obtain ⟨k,rfl⟩ := (Word.name_iff m.ind v).mp h
  exact ⟨_,(Graph.of_text F k).mono (limit_mono F (Word.left_le_cat_scale m.ind
    (m.R.ticks k) (m.R.word [.v])))⟩

theorem Graph.zero (h : Graph F n (m.R.word [.v]) x) :
    x = (m.R.stream m.ind).empty := by
  have gz : Graph F (m.R.emb 256) (m.R.word [.v]) (m.R.stream m.ind).empty :=
    ⟨_,(leftId _).symm,Count.empty _ _⟩
  exact h.unique gz

theorem Graph.digit (h : Graph F n v x) (f : Graph F l w y)
    (hd : Word.digitName b v w) (hw : w ≠ m.R.word [.v]) :
    y = m.R.word (F.part b) ⋄ x := by
  obtain ⟨k,rfl⟩ := (Word.name_iff m.ind v).mp hd.1
  obtain ⟨t,rfl⟩ := (Word.name_iff m.ind w).mp hd.2.1
  rw [h.unique (Graph.of_text F k),f.unique (Graph.of_text F t)]
  apply text_step
  refine ⟨?_,?_⟩
  · intro e
    apply hw
    apply hd.2.1.raw_ext (Word.var_name m.ind m.R 0)
    rw [Word.longVar_raw,(Word.eq_empty _).mp e]
    rfl
  · have hu := hd.2.2
    rw [Word.longVar_raw,Word.longVar_raw] at hu
    cases b
    · change m.R.mulFn k.scale (m.R.longVar m.ind k).raw = _ at hu
      rw [Word.longVar_raw] at hu
      exact hu
    · change m.R.mulFn (m.R.mulFn k.scale k.scale) (m.R.emb 16) = _
      rw [m.R.mul_assoc]
      exact hu

end SIT.NameTrace
