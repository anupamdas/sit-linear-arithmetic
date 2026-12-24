import Blocks.Trace

/-!
# Grouping an ordinary proof into blocks

This file works at the decoded list level. In particular it makes no
assumption about availability of bit masks in a nonstandard model.
-/

namespace Blocks
open SIT SIT.Replay SIT.Form

structure Chunk where
  body : List Fm
  claim : Fm
  deriving DecidableEq

def Chunk.lines (s : Chunk) := s.body ++ [s.claim]
def flatten (ss : List Chunk) := ss.flatMap Chunk.lines
def exports (ss : List Chunk) := ss.map Chunk.claim

variable {C : Calculus Fm Nat} {ss tt : List Chunk} {s : Chunk}
  {p q P : List Fm} {a b : Fm}

inductive Good (C : Calculus Fm Nat) : List Chunk → Prop where
  | nil : Good C []
  | snoc {ss : List Chunk} {s : Chunk} (prior : Good C ss)
      (localProof : Derivation C (exports ss) s.lines) : Good C (ss ++ [s])

@[simp] theorem exports_append (ss tt : List Chunk) :
    exports (ss ++ tt) = exports ss ++ exports tt := List.map_append
@[simp] theorem exports_one (s : Chunk) : exports [s] = [s.claim] := rfl
@[simp] theorem flatten_append (ss tt : List Chunk) :
    flatten (ss ++ tt) = flatten ss ++ flatten tt := List.flatMap_append
@[simp] theorem flatten_one (s : Chunk) : flatten [s] = s.lines := by simp [flatten]

theorem mem_export (h : a ∈ exports ss) : a ∈ flatten ss := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  exact List.mem_flatMap.mpr ⟨_,hs,by simp [Chunk.lines]⟩

theorem Good.one (d : Derivation C [] (p ++ [a])) :
    Good C [⟨p,a⟩] := Good.snoc (ss := []) (s := ⟨p,a⟩) .nil d

theorem Good.concat (left : Good C ss) (right : Good C tt) : Good C (ss ++ tt) := by
  induction right with
  | nil => simpa using left
  | @snoc tt s _ h ih =>
    rw [← List.append_assoc]
    apply ih.snoc
    rw [exports_append]
    exact h.weaken fun _ hu => List.mem_append_right _ hu

theorem Good.last (h : Good C ss) (step : Step C (exports ss) a) :
    Good C (ss ++ [⟨[],a⟩]) := h.snoc (.single step)

theorem Good.project (h : Good C ss) : Derivation C [] (flatten ss) := by
  induction h with
  | nil => exact .nil
  | snoc _ d ih =>
    rw [flatten_append,flatten_one]
    apply ih.append
    exact d.weaken fun _ he => List.mem_append_right _ (mem_export he)

def Checks (C : Calculus Fm Nat) (p : List Fm) (a : Fm) :=
  ∃ ss s, Good C (ss ++ [s]) ∧ s.claim = a ∧ flatten (ss ++ [s]) = p

theorem checks_iff :
    Checks C p a ↔ ∃ l, p = l ++ [a] ∧ Derivation C [] p := by
  constructor
  · rintro ⟨ss,s,h,rfl,rfl⟩
    exact ⟨flatten ss ++ s.body,by simp [Chunk.lines],h.project⟩
  · rintro ⟨l,rfl,h⟩
    exact ⟨[],⟨l,a⟩,Good.one h,rfl,by simp [Chunk.lines,flatten]⟩

theorem checks_exists : (∃ p, Checks C p a) ↔ Proves C a := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨l,rfl,d⟩ := checks_iff.mp h
    exact ⟨l,d⟩
  · rintro ⟨p,d⟩
    exact ⟨_,checks_iff.mpr ⟨p,rfl,d⟩⟩

theorem Checks.mp (h : Checks C p (C.imp a b)) (k : Checks C q a) :
    Checks C (p ++ q ++ [b]) b := by
  obtain ⟨ss,s,h,hs,rfl⟩ := h
  obtain ⟨tt,t,k,ht,rfl⟩ := k
  refine ⟨_,⟨[],b⟩,(h.concat k).last (Step.mp (a := a) ?_ ?_),rfl,?_⟩
  · simp only [exports_append,exports_one,ht,List.mem_append,List.mem_singleton]; simp
  · simp only [exports_append,exports_one,hs,List.mem_append,List.mem_singleton]; simp
  · simp only [flatten_append,flatten_one,Chunk.lines,List.nil_append]

theorem Checks.gen (h : Checks C p a) (i : Nat) :
    Checks C (p ++ [C.all i a]) (C.all i a) := by
  obtain ⟨ss,s,h,hs,rfl⟩ := h
  exact ⟨_,⟨[],_⟩,h.last (.gen i (by simp [hs])),rfl,by simp only [flatten_append,flatten_one,Chunk.lines,List.nil_append]⟩

def Kept (keep : Chunk → Bool) (ss : List Chunk) := flatten (ss.filter keep)

def Covered (P : List Fm) (keep : Chunk → Bool) (ss : List Chunk) :=
  ∀ s ∈ ss, keep s = false → s.claim ∈ P

variable {keep : Chunk → Bool}

theorem Covered.sub (cover : Covered P keep ss) :
    ∀ a ∈ exports ss, a ∈ P ++ Kept keep ss := by
  intro a ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  cases e : keep s with
  | false => exact List.mem_append_left _ (cover s hs e)
  | true =>
    exact List.mem_append_right _ (mem_export
      (List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,e⟩,rfl⟩))

/-- All deleted blocks may have arbitrary private lines. Their claims
alone have to be among the hypotheses. -/
theorem Good.extract (h : Good C ss) (cover : Covered P keep ss) :
    Derivation C P (Kept keep ss) := by
  induction h with
  | nil => exact .nil
  | @snoc ss s _ d ih =>
    have cur : Covered P keep ss := fun t ht => cover t (List.mem_append_left _ ht)
    cases e : keep s with
    | false => simpa [Kept,e] using ih cur
    | true =>
      have g := (ih cur).append (d.weaken cur.sub)
      simpa [Kept,e] using g

theorem Good.extract_final (h : Good C (ss ++ [s])) (cover : Covered P keep (ss ++ [s]))
    (outside : s.claim ∉ P) :
    ∃ l, Kept keep (ss ++ [s]) = l ++ [s.claim] ∧
      Derivation C P (l ++ [s.claim]) := by
  have e : keep s = true := by
    cases he : keep s with
    | true => rfl
    | false => exact False.elim (outside (cover s (by simp) he))
  have g : Kept keep (ss ++ [s]) = (Kept keep ss ++ s.body) ++ [s.claim] := by
    simp [Kept,e,Chunk.lines]
  exact ⟨_,g,g ▸ h.extract cover⟩

theorem kept_cost (keep : Chunk → Bool) (ss : List Chunk) (w : Fm → Nat) :
    cost w (Kept keep ss) = ((ss.filter keep).map (fun s => cost w s.lines)).sum := by
  unfold Kept
  generalize ss.filter keep = us
  induction us with
  | nil => rfl
  | cons s us ih => simp only [flatten,List.flatMap_cons,cost_append,List.map_cons,
      List.sum_cons]; exact congrArg (cost w s.lines + ·) ih

theorem Closed.derivation {Γ : Fm → Prop} (g : Closed Γ)
    (hp : ∀ z ∈ P, Γ z) (d : Derivation S P p) : ∀ z ∈ p, Γ z := by
  induction d with
  | nil => simp
  | @snoc p a _ h ih =>
    have hprev : ∀ z ∈ P ++ p, Γ z :=
      fun z hz => (List.mem_append.mp hz).elim (hp z) (ih z)
    intro z hz
    rcases List.mem_append.mp hz with he|he
    · exact ih _ he
    cases List.mem_singleton.mp he
    cases h with
    | ax ha => exact g.thm _ ⟨[],.single (.ax ha)⟩
    | mp ha hi => exact g.mp _ _ (hprev _ hi) (hprev _ ha)
    | gen i ha => exact g.gen i _ (hprev _ ha)

end Blocks

