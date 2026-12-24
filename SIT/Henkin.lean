import SIT.Access

/-!
# Witness requirements in the canonical frame

Each step adds one implication to the list of requirements. This
preserves satisfiability, possibly at a different world. A finite
propositional deduction from the union would already hold in every
world satisfying one finite stage.
-/

namespace SIT.Canon
open Form

namespace Henkin

variable {b : List Fm} {a : Fm} {Γ : List Fm}

/-- The extra number requests a witness index above a given bound. -/
structure Request where
  x : Nat
  k : Nat
  body : Fm
  wf : body.WF

/-- Here the constructor is only an injective encoding of a triple. -/
def Request.index (r : Request) := Words.code (.bd r.x r.k r.body)

theorem Request.index_inj {r s : Request} (h : r.index = s.index) : r = s := by
  obtain ⟨x, k, body, hw⟩ := r
  obtain ⟨y, l, other, ho⟩ := s
  obtain ⟨rfl, rfl, rfl⟩ := Form.bd.inj (Words.code_inj h)
  rfl

theorem le_sum {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    rw [List.sum_cons]
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

def Request.names (r : Request) (Γ : List Fm) :=
  r.x :: r.k :: (r.body.vars ++ Γ.flatMap Form.vars)

def Request.fresh (r : Request) (Γ : List Fm) := (r.names Γ).sum + 1

theorem Request.outside (r : Request) (Γ : List Fm) :
    r.fresh Γ ∉ r.names Γ :=
  fun h => Nat.not_succ_le_self _ (le_sum h)

theorem Request.above (r : Request) (Γ : List Fm) : r.k < r.fresh Γ :=
  Nat.lt_succ_of_le (le_sum (l := r.names Γ) (by simp [names]))

def Request.requirement (r : Request) (y : Nat) : Fm :=
  imp (ex r.x r.body) (ex r.x (conj (Form.eq r.x y) r.body))

theorem Request.requirement_wf (r : Request) (y : Nat) : (r.requirement y).WF :=
  ⟨r.wf, True.intro, r.wf⟩

def Models (w : World b) (Γ : List Fm) := ∀ z ∈ Γ, w.holds z

def Good (b : List Fm) (Γ : List Fm) :=
  (∀ z ∈ Γ, z.WF) ∧ ∃ w : World b, Models w Γ

/-- If the existential holds, choose a world witnessing it. Reassign y
    there to match x and commute the two existential quantifiers. -/
theorem Request.realize (r : Request) (w : World b) (y : Nat)
    (hy : y ≠ r.x) (ha : y ∉ r.body.vars) :
    ∃ u : World b, Rel y w u ∧ u.holds (r.requirement y) := by
  by_cases he : w.holds (ex r.x r.body)
  · obtain ⟨s, rs, hs⟩ := (w.ex_iff _ _).mp he
    obtain ⟨t, rt, ht⟩ := (s.ex_iff y (Form.eq y r.x)).mp (s.ax (.den y r.x hy))
    have hm := t.mp (t.ax (.eqSymm y r.x)) ht
    have hbody := (rt.preserve r.wf (fresh_of_not_mem_vars ha)).mp hs
    have hc := (t.conj_iff _ _).mpr ⟨hm, hbody⟩
    have hex := (w.ex_iff r.x _).mpr ⟨s, rs, (s.ex_iff y _).mpr ⟨t, rt, hc⟩⟩
    obtain ⟨u, ru, hu⟩ := (w.ex_iff y _).mp (w.ex_comm r.x y _ hex)
    exact ⟨u, ru, (u.imp _ _).mpr (fun _ => hu)⟩
  · exact ⟨w, Rel.refl w y, (w.imp _ _).mpr (fun h => False.elim (he h))⟩

def Request.add (r : Request) (Γ : List Fm) :=
  r.requirement (r.fresh Γ) :: Γ

theorem Request.good_add (r : Request) (h : Good b Γ) : Good b (r.add Γ) := by
  obtain ⟨hw, w, hm⟩ := h
  let y := r.fresh Γ
  have hf : y ∉ r.names Γ := r.outside Γ
  simp only [names, List.mem_cons, List.mem_append, not_or] at hf
  obtain ⟨u, hu, hs⟩ := r.realize w y hf.1 hf.2.2.1
  constructor
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact r.requirement_wf _
    · exact hw z hz
  · refine ⟨u, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hs
    · have hy : y ∉ z.vars :=
        fun hy => hf.2.2.2 (List.mem_flatMap.mpr ⟨z, hz, hy⟩)
      exact (hu.preserve (hw z hz) (fresh_of_not_mem_vars hy)).mp (hm z hz)

noncomputable def nextList (n : Nat) (Γ : List Fm) : List Fm := by
  classical
  exact if h : ∃ r : Request, r.index = n then (Classical.choose h).add Γ else Γ

theorem at_index (r : Request) : nextList r.index Γ = r.add Γ := by
  have h : ∃ s : Request, s.index = r.index := ⟨r, rfl⟩
  unfold nextList
  rw [dif_pos h, Request.index_inj (Classical.choose_spec h)]

theorem next_good (n : Nat) (h : Good b Γ) : Good b (nextList n Γ) := by
  unfold nextList
  split
  · exact Request.good_add _ h
  · exact h

noncomputable def stage (a : Fm) : Nat → List Fm
  | 0 => [neg a]
  | n+1 => nextList n (stage a n)

/-- Every requirement remains in all later lists. -/
theorem mono {m n : Nat} (h : m ≤ n) : ∀ z ∈ stage a m, z ∈ stage a n := by
  intro z hz
  induction h with
  | refl => exact hz
  | step _ ih =>
    rw [stage]
    unfold nextList
    split
    · exact List.mem_cons_of_mem _ ih
    · exact ih

theorem no_hyp (h : Ded b (fun _ => False) a) : Provable b a := by
  induction h with
  | thm p => exact p
  | hyp p => exact False.elim p
  | mp _ _ ih ia => exact ih.mp ia

theorem good_stage (hw : a.WF) (hn : ¬ Provable b a) (n : Nat) : Good b (stage a n) := by
  induction n with
  | zero =>
    obtain ⟨w, _, hw'⟩ := extend (b := b) (Γ := fun _ => False) (a := a)
      (fun hd => hn (no_hyp hd))
    constructor
    · intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact hw
    · refine ⟨w, ?_⟩
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact (w.neg a).mpr hw'
  | succ n ih => exact next_good n ih

def union (a z : Fm) := ∃ n, z ∈ stage a n

theorem finite {z : Fm} (h : Ded b (union a) z) :
    ∃ n, ∀ w : World b, Models w (stage a n) → w.holds z := by
  induction h with
  | thm hp => exact ⟨0, fun w _ => w.thm hp⟩
  | hyp hz =>
    obtain ⟨n, hn⟩ := hz
    exact ⟨n, fun _ h => h _ hn⟩
  | mp _ _ ih ia =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := ia
    refine ⟨max n m, fun w h => ?_⟩
    exact w.mp (hn w (fun u hu => h u (mono (Nat.le_max_left n m) u hu)))
      (hm w (fun u hu => h u (mono (Nat.le_max_right n m) u hu)))

theorem avoids (hw : a.WF) (hn : ¬ Provable b a) : ¬ Ded b (union a) a := by
  intro hd
  obtain ⟨n, hf⟩ := finite hd
  obtain ⟨w, hm⟩ := (good_stage hw hn n).2
  exact (w.neg a).mp (hm _ (mono (Nat.zero_le n) _ (List.mem_singleton_self _))) (hf w hm)

theorem rich {w : World b} (h : ∀ z, union a z → w.holds z) : Rich w := by
  intro x A hA he l
  let r : Request := ⟨x, l.sum, A, hA⟩
  let Γ := stage a r.index
  let y := r.fresh Γ
  have hy : y ∉ l := fun hl => Nat.not_le_of_gt (r.above Γ) (le_sum hl)
  have hr : union a (r.requirement y) := by
    refine ⟨r.index + 1, ?_⟩
    rw [stage, at_index]
    exact List.mem_cons_self ..
  exact ⟨y, hy, w.mp (h _ hr) he⟩

end Henkin

/-- A failure of provability has a counterworld with witnesses outside
    any prescribed finite list of variables. -/
theorem rich_counter {b : List Fm} {a : Fm} (hw : a.WF) (hn : ¬ Provable b a) :
    ∃ w : World b, Rich w ∧ ¬ w.holds a := by
  obtain ⟨w, h, ha⟩ := extend (Henkin.avoids hw hn)
  exact ⟨w, Henkin.rich h, ha⟩

end SIT.Canon
