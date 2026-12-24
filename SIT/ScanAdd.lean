import SIT.ScanSum

/-! Bounded induction for the count of a concatenation. The one-place case
is proved first, by reducing an odd prefix to a shorter prefix in the next row. -/
namespace SIT.Scan
open UniformB Semantics.RingOps
open Param (Model)
variable {m : Model} {n : m.D} {H : Test} {x y a p v k : m.R.Word}

theorem tally_bound (H : Test) (hH : TestDef H) (x : m.R.Word) :
    m.M.le (tally H hH x).scale (cap x) :=
  m.R.trans (tally_small H hH x).le (sq_le_cap x)

def selected (single : Bool) (x p a : m.R.Word) :=
  if single then x = p ∧ One a else x = a

def rightVal (single : Bool) (H : Test) (m : Model) (n : m.D) (a k : m.R.Word) :=
  if single then k = flag m (H m a) else Value H m n a k

noncomputable def rightFactor (single : Bool) (H : Test) (hH : TestDef H) (a : m.R.Word) :=
  if single then flag m (H m a) else tally H hH a

def AddAt (single : Bool) (H : Test) (hH : TestDef H) (m : Model) (n : m.D) (x : m.R.Word) :=
  ∀ p a : m.R.Word, selected single x p a → m.M.le (cap (p ⋄ a)) n →
    (tally H hH (p ⋄ a)).scale =
      m.R.mulFn (tally H hH p).scale (rightFactor single H hH a).scale

def BAdd (single : Bool) (H : Test) (m : Model) (n : m.D) (x : m.R.Word) :=
  ∀ v : m.R.Word, m.M.le v.scale n → m.M.le (cap v) n →
    ∀ p a, v = p ⋄ a → selected single x p a →
    ∃ u : m.R.Word, m.M.le u.scale n ∧ ∃ b : m.R.Word, m.M.le b.scale n ∧
    ∃ r : m.R.Word, m.M.le r.scale n ∧
      Value H m n p u ∧ rightVal single H m n a b ∧ Value H m n v r ∧
      m.R.mulFn u.scale b.scale = r.scale

theorem add_iff {single : Bool} (hH : TestDef H) :
    BAdd single H m n x ↔ AddAt single H hH m n x := by
  have l (p a : m.R.Word) (hc : m.M.le (cap (p ⋄ a)) n) :
      m.M.le (cap p) n ∧ m.M.le (cap a) n :=
    ⟨m.R.trans (cap_mono (Word.left_le_cat_scale m.ind _ _)) hc,
     m.R.trans (cap_mono (Word.right_le_cat_scale m.ind _ _)) hc⟩
  constructor
  · intro h p a sel hc
    obtain ⟨u,_,b,_,r,_,hu,hb,hr,he⟩ :=
      h _ (m.R.trans (scale_le_cap _) hc) hc p a rfl sel
    have eb : rightFactor single H hH a = b := by
      cases single
      · exact (value_iff hH (l p a hc).2).mp hb
      · exact Eq.symm hb
    rw [(value_iff hH hc).mp hr,(value_iff hH (l p a hc).1).mp hu,eb,he]
  · rintro h v _ hc p a rfl sel
    obtain ⟨hp,ha⟩ := l p a hc
    refine ⟨_,m.R.trans (tally_bound H hH _) hp,rightFactor single H hH a,?_,
      _,m.R.trans (tally_bound H hH _) hc,(value_iff hH hp).mpr rfl,?_,
      (value_iff hH hc).mpr rfl,(h _ _ sel hc).symm⟩
    · cases single
      · exact m.R.trans (tally_bound H hH _) ha
      · have ho : One a := (show x = p ∧ One a from sel).2
        have e := m.R.trans (scale_le_cap a) ha
        rw [show a.scale = m.R.emb 16 from ho] at e
        exact m.R.trans (flag_bound _ _) e
    · cases single
      · exact (value_iff hH ha).mpr rfl
      · rfl

end SIT.Scan

namespace SIT.UniformB
open Scan
open Param (Ctx Fun WFun)
variable {Γ : Ctx} {H : Test} {n : Fun Γ} {x : WFun Γ}
theorem bAddDef (single : Bool) (hH : TestDef H)
    (c : Constants Γ) (hn : Num Γ n) (hx : WNum Γ x) :
    Pred Γ (fun m i => BAdd single H m (n m i) (x m i)) := by
  apply Pred.allWord c hn
  intro Δ ρ e v hv
  refine (hv.scanCapLe (hn.lift e) (c.lift e)).imp ?_
  apply hv.allCut (c.lift e)
  intro Θ σ f p a hp ha
  have g := e.comp f
  refine Pred.imp ?_ ?_
  · cases single
    · exact (hx.lift g).eq ha
    · exact ((hx.lift g).eq hp).and (ha.oneDigit (c.lift g))
  apply Pred.exWord3 (c.lift g) (hn.lift g)
  intro Ω τ t u b r hu hb hr
  have s := g.comp t
  refine ((hp.lift t).value hu (hn.lift s) (c.lift s) hH).and (Pred.and ?_
    (((hv.lift (f.comp t)).value hr (hn.lift s) (c.lift s) hH).and
    (hu.scale.mul hb.scale hr.scale)))
  cases single
  · exact (ha.lift t).value hb (hn.lift s) (c.lift s) hH
  · exact hb.flag (c.lift s) (hH (c.lift s) (ha.lift t))
end SIT.UniformB

namespace SIT.Scan
open UniformB Semantics.RingOps
open Param (Model)
variable {m : Model} {n : m.D} {H : Test} {x y a b p v k : m.R.Word}

theorem increment_aux (hH : TestDef H) (hb : One b) (hc : m.M.le (cap (x ⋄ b)) n)
    (ih : ∀ y : m.R.Word, m.R.LT y.scale x.scale → AddAt true high highDef m n y) :
    Increment H hH x b := by
  obtain ⟨y,a,h,_,_⟩ := run hH x
  rcases h with ⟨_,h⟩|⟨ha,z,rfl,h⟩
  · exact even_inc hH h hb
  apply odd_inc hH h ha hb
  have ht : Half H (z ⋄ a) y a := .inr ⟨ha,z,rfl,h⟩
  have ht' : Half H ((z ⋄ a) ⋄ b) (y ⋄ emit H y a b) (m.R.stream m.ind).empty :=
    .inl ⟨rfl,(even_snoc ha hb (one_output _)).mpr ⟨h,rfl⟩⟩
  have ly := ht.short (fun e => ha.ne ((m.R.stream m.ind).unit e).2)
  have f := ih y ly y (emit H y a b) (show y = y ∧ One _ from ⟨rfl,one_output _⟩)
    (m.R.trans (cap_mono ht'.bounds.1) hc)
  simpa only [Increment,rightFactor,if_true,flag_scale] using f

theorem add_induction (single : Bool) (hH : TestDef H)
    (step : ∀ x : m.R.Word, (∀ y : m.R.Word, m.R.LT y.scale x.scale →
      AddAt single H hH m n y) → AddAt single H hH m n x) :
    ∀ x : m.R.Word, m.M.le x.scale n → AddAt single H hH m n x := by
  refine wordInduction (P := AddAt single H hH) ?_ m n ?_
  · intro Γ l w c hl hw
    exact (bAddDef single hH c hl hw).congr (fun _ _ => add_iff hH)
  · intro x _; exact step x

theorem high_inc (m : Model) (n : m.D) :
    ∀ x : m.R.Word, m.M.le x.scale n → AddAt true high highDef m n x := by
  apply add_induction
  intro x ih p a hs hc
  obtain ⟨rfl,ha⟩ := (show x = p ∧ One a from hs)
  simpa only [Increment,rightFactor,if_true,flag_scale] using increment_aux highDef ha hc ih

theorem tally_snoc (H : Test) (hH : TestDef H) (x : m.R.Word) (ha : One a) :
    (tally H hH (x ⋄ a)).scale =
      m.R.mulFn (tally H hH x).scale (m.R.emb (16 ^ bit (H m a))) := by
  refine increment_aux hH ha (m.R.refl _) ?_
  intro y e
  exact high_inc m _ y (m.R.trans (m.R.le_of_lt e)
    (m.R.trans (Word.left_le_cat_scale m.ind x a) (scale_le_cap _)))

theorem tally_add (H : Test) (hH : TestDef H) (x y : m.R.Word) :
    (tally H hH (x ⋄ y)).scale = m.R.mulFn (tally H hH x).scale (tally H hH y).scale := by
  have all : ∀ z : m.R.Word, m.M.le z.scale (cap (x ⋄ y)) →
      AddAt false H hH m (cap (x ⋄ y)) z := by
    apply add_induction
    intro z ih p a hs hc
    have he : z = a := hs
    subst a
    change (tally H hH _).scale = m.R.mulFn _ (tally H hH z).scale
    by_cases hz : z = (m.R.stream m.ind).empty
    · rw [hz,rightId,tally_nil]; exact (m.R.mul_one _).symm
    obtain ⟨q,b,rfl,hb⟩ := last hz
    rw [← assoc] at hc
    have g := ih q (shorter _ hb) p q rfl (m.R.trans (cap_mono
      (Word.left_le_cat_scale m.ind (p ⋄ q) b)) hc)
    rw [← assoc, tally_snoc H hH _ hb,tally_snoc H hH q hb,g,m.R.mul_assoc]
    rfl
  exact all y (m.R.trans (Word.right_le_cat_scale m.ind x y) (scale_le_cap _))
    x y rfl (m.R.refl _)

theorem tally_cat (H : Test) (hH : TestDef H) {x y : m.R.Word}
    (_hx : (m.R.stream m.ind).clean x) (_hy : (m.R.stream m.ind).clean y) :
    (tally H hH (x ⋄ y)).scale = m.R.mulFn (tally H hH x).scale (tally H hH y).scale :=
  tally_add H hH x y

end SIT.Scan
