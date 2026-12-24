import Blocks.Rebound

/-! # Common majorants for all evaluations on a fixed interval -/
namespace Blocks.Cut
open SIT SIT.Semantics SIT.FragBuss Blocks.Weak Blocks.Local

variable {D : Type} {R : Ops D} {σ τ : Val D} {I : Cut R} {x y : D}

def Below (R : Ops D) (σ τ : Val D) := ∀ i, R.le (σ i) (τ i)

theorem Below.set (h : Below R σ τ) (i : Nat) (e : R.le x y) :
    Below R (Semantics.set σ i x) (Semantics.set τ i y) := by
  intro j
  by_cases he : j = i
  · subst j; rw [set_self,set_self]; exact e
  · rw [set_other he,set_other he]; exact h j

theorem mem_set (hτ : ∀ j, I.mem (τ j)) (i : Nat) (h : I.mem x) :
    ∀ j, I.mem (set τ i x j) := by
  intro j
  by_cases he : j = i
  · subst j; rw [set_self]; exact h
  · rw [set_other he]; exact hτ _

variable (b : R.Basic) (h : PInduction R) (g : I.Mult)
include b h g

theorem major (t : Term) (hτ : ∀ j, I.mem (τ j)) :
    ∃ u, I.mem u ∧ ∀ σ, Below R σ τ → R.le (R.eval σ t) u := by
  induction t with
  | var i => exact ⟨_,hτ i,fun _ he => he i⟩
  | zero => exact ⟨_,I.one,fun _ _ => b.discrete.least _⟩
  | one => exact ⟨_,I.one,fun _ _ => b.discrete.refl _⟩
  | succ t ih =>
    obtain ⟨u,hu,he⟩ := ih
    exact ⟨_,I.succ hu,fun σ hb => (b.discrete.add_le _ _ _).mp (he σ hb)⟩
  | len t ih =>
    obtain ⟨u,hu,he⟩ := ih
    exact ⟨_,hu,fun σ hb => b.discrete.trans (Weak.len_le b h _) (he σ hb)⟩
  | half t ih =>
    obtain ⟨u,hu,he⟩ := ih
    exact ⟨_,hu,fun σ hb => b.discrete.trans (half_bound b _) (he σ hb)⟩
  | msp t s ih _ =>
    obtain ⟨u,hu,he⟩ := ih
    exact ⟨_,hu,fun σ hb => b.discrete.trans (msp_le b _ _) (he σ hb)⟩
  | add s t hs ht =>
    obtain ⟨u,hu,e⟩ := hs
    obtain ⟨v,hv,f⟩ := ht
    exact ⟨_,I.add hu hv,fun σ hb => add_mono b (e σ hb) (f σ hb)⟩
  | mul s t hs ht =>
    obtain ⟨u,hu,e⟩ := hs
    obtain ⟨v,hv,f⟩ := ht
    exact ⟨_,g hu hv,fun σ hb => mul_mono b (e σ hb) (f σ hb)⟩

theorem estimate {a : Formula} (ha : a.bounded = true) (hτ : ∀ j, I.mem (τ j)) :
    ∃ u, I.mem u ∧ ∀ σ, Below R σ τ → covers R u σ a := by
  induction a generalizing τ with
  | eq | le => exact ⟨_,I.one,fun _ _ => trivial⟩
  | all | ex => contradiction
  | neg a ih => exact ih ha hτ
  | imp a c ia ic | iff a c ia ic =>
    simp only [Formula.bounded,Bool.and_eq_true] at ha
    obtain ⟨u,hu,ea⟩ := ia ha.1 hτ
    obtain ⟨v,hv,ec⟩ := ic ha.2 hτ
    exact ⟨_,I.add hu hv,fun σ hb =>
      ⟨(ea σ hb).up b (le_add b _ _),(ec σ hb).up b (le_right b _ _)⟩⟩
  | ball i t a ih | bex i t a ih =>
    simp only [Formula.bounded,Bool.and_eq_true] at ha
    obtain ⟨u,hu,he⟩ := major b h g t hτ
    obtain ⟨w,hw,ea⟩ := ih ha.2 (mem_set hτ i hu)
    refine ⟨_,I.add hu hw,?_⟩
    intro σ hb
    refine ⟨b.discrete.trans (he _ hb) (le_add b _ _),?_⟩
    intro z hz
    exact (ea _ (hb.set i (b.discrete.trans hz (he _ hb)))).up b (le_right b _ _)

end Blocks.Cut

