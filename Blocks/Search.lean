import Blocks.Size

/-!
# The short-proof search problem

The trial parameters are two integers below 2^k and two at most k.
A finite closure in an exponential-size universe is sufficient. This
file proves both one-sided implications without bounding the expanded
sizes of the formulas in an arbitrary successful trial.
-/

namespace Blocks.Search
open SIT SIT.Form SIT.Replay

variable {a b : Fm} {P F l p : List Fm} {t k j : Nat} {V W Γ : Fm → Prop}
  {u : Trial}

def Universe (P F : List Fm) (k : Nat) (u : Trial) (a : Fm) :=
  a ∈ P ∨ a ∈ F ∨ a.len ≤ k ∨ u.Shows a

inductive Reach (P : List Fm) (V : Fm → Prop) : Fm → Prop where
  | initial {a} : a ∈ P → Reach P V a
  | ax {a} : V a → S.ax a → Reach P V a
  | mp {a b} : V b → Reach P V a → Reach P V (imp a b) → Reach P V b
  | gen {a i} : V (all i a) → Reach P V a → Reach P V (all i a)

def Accept (P F : List Fm) (k : Nat) :=
  ∃ u, u.Small k ∧ ∃ a ∈ F, Reach P (Universe P F k u) a

theorem Reach.sound (h : Reach P V a) (hg : Closed Γ) (hp : ∀ z ∈ P, Γ z) : Γ a := by
  induction h with
  | initial h => exact hp _ h
  | ax _ h => exact hg.thm _ ⟨[],.single (.ax h)⟩
  | mp _ _ _ h1 h2 => exact hg.mp _ _ h2 h1
  | gen _ _ h => exact hg.gen _ _ h

theorem rejection (hg : Closed Γ) (hp : ∀ z ∈ P, Γ z) (hf : ∀ z ∈ F, ¬ Γ z) (k : Nat) :
    ¬ Accept P F k := by
  rintro ⟨_,_,a,ha,h⟩
  exact hf a ha (h.sound hg hp)

theorem Reach.mono (h : Reach P V a) (sub : ∀ z, V z → W z) : Reach P W a := by
  induction h with
  | initial h => exact .initial h
  | ax h h' => exact .ax (sub _ h) h'
  | mp h _ _ h1 h2 => exact .mp (sub _ h) h1 h2
  | gen h _ h1 => exact .gen (sub _ h) h1

theorem Accept.mono (h : Accept P F k) (hk : k ≤ j) : Accept P F j := by
  obtain ⟨u,⟨h1,h2,h3,h4⟩,a,ha,h⟩ := h
  have h' := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  refine ⟨u,⟨Nat.le_trans h1 hk,Nat.lt_of_lt_of_le h2 h',Nat.le_trans h3 hk,
      Nat.lt_of_lt_of_le h4 h'⟩,a,ha,h.mono ?_⟩
  exact fun _ g => g.imp_right (fun t => t.imp_right
    (fun z => z.imp_left (fun s => Nat.le_trans s hk)))

theorem reach_all (h : Derivation S P p) (vis : ∀ z ∈ p, V z) :
    ∀ a ∈ p, Reach P V a := by
  induction h with
  | nil => simp
  | @snoc l b _ step ih =>
    have prior := ih (fun z hz => vis _ (List.mem_append_left _ hz))
    have prev : ∀ z ∈ P ++ l, Reach P V z :=
      fun z hz => (List.mem_append.mp hz).elim Reach.initial (prior z)
    intro a ha
    rcases List.mem_append.mp ha with hn|hn
    · exact prior _ hn
    cases List.mem_singleton.mp hn
    have hb := vis _ (List.mem_append.mpr (Or.inr hn))
    cases step with
    | ax h => exact .ax hb h
    | mp h1 h2 => exact .mp hb (prev _ h1) (prev _ h2)
    | gen _ h => exact .gen hb (prev _ h)

theorem from_trial (h : threshold ≤ bits (cost weight p))
    (s : Saving p (bits (cost weight p)) t)
    (d : Derivation S P p) (hp : Short t P)
    (ha : a ∈ p) (hf : a ∈ F) (hlen : a.len ≤ t) :
    Accept P F (budget t p) := by
  refine ⟨_,trial_budget h s,a,hf,?_⟩
  have vis : ∀ z ∈ p.map (trim t p), Universe P F (budget t p) (trial t p) z := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    exact .inr (.inr (trim_visible h s hb))
  apply reach_all (trim_derivation hp (p := p) (fun _ h => h) d) vis
  exact List.mem_map.mpr ⟨a,ha,if_pos hlen⟩

def start (P F : List Fm) := max threshold (cost weight (P ++ F))

/-- A trial with k*l ≤ constant*m. The constant is independent of
the sets of hypotheses and targets. Their costs only affect the point
after which the theorem applies. -/
theorem compression (d : Derivation S P p) (ha : a ∈ p) (hf : a ∈ F)
    (h : start P F ≤ bits (cost weight p)) :
    ∃ k, Accept P F k ∧
      bits (cost weight p)*k ≤ allowance recordFactor*cost weight p := by
  have hl := Nat.le_trans (Nat.le_max_left ..) h
  obtain ⟨t,s⟩ := cutoff p (Nat.le_trans (Nat.le_max_left ..) hl)
  have hb : cost weight (P ++ F) ≤ t := Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans h s.lo)
  have hs : Short t (P ++ F) := fun a h =>
    Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_trans (member_weight h) hb)
  exact ⟨_,from_trial hl s d (fun _ he => hs _ (List.mem_append_left _ he)) ha hf
    (hs _ (List.mem_append_right _ hf)),budget_estimate s⟩

/-- When a search rejected at k and L ≤ r*k, a proof of length at most
c*L must have bounded binary length, with an explicit bound. -/
theorem small_rejected {L c r : Nat} (d : Derivation S P p) (ha : a ∈ p)
    (hf : a ∈ F) (no : ¬ Accept P F k)
    (m : cost weight p ≤ c*L) (hL : L ≤ r*k) :
    bits (cost weight p) < max (start P F) (allowance recordFactor*c*r) := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨j,hj,hb⟩ := compression d ha hf (Nat.le_trans (Nat.le_max_left ..) h)
  have e : allowance recordFactor*c*r ≤ bits (cost weight p) :=
    Nat.le_trans (Nat.le_max_right ..) h
  have bound : bits (cost weight p)*j ≤ bits (cost weight p)*k := by
    calc
      _ ≤ allowance recordFactor * cost weight p := hb
      _ ≤ allowance recordFactor * (c * (r*k)) :=
        Nat.mul_le_mul_left _ (Nat.le_trans m (Nat.mul_le_mul_left _ hL))
      _ = allowance recordFactor*c*r*k := by simp only [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ e
  exact no (hj.mono (Nat.le_of_mul_le_mul_left bound (bits_pos _)))

/-- Direct combination with the block deletion theorem. Only the kept
lines are charged. -/
theorem extracted_small {ss : List Chunk} {s : Chunk} {keep : Chunk → Bool}
    (h : Good S (ss ++ [s])) (cover : Covered P keep (ss ++ [s]))
    (outside : s.claim ∉ P) (hf : s.claim ∈ F) {L c r : Nat}
    (no : ¬ Accept P F k)
    (m : cost weight (Kept keep (ss ++ [s])) ≤ c*L) (hL : L ≤ r*k) :
    bits (cost weight (Kept keep (ss ++ [s]))) <
      max (start P F) (allowance recordFactor*c*r) := by
  obtain ⟨l,g,d⟩ := h.extract_final cover outside
  rw [g] at m ⊢
  exact small_rejected d (by simp) hf no m hL

end Blocks.Search

