import SIT.UniformCat
import SIT.Locations

/-!
# Marking on arbitrary proof words

Use one copy of the input stream per path through the fixed outer
patterns. Every printed line contributes a slot on each copy.
The depth is standard. The proof, its line prefixes and all formula
words can be nonstandard. No parsing history for the proof is used.

The parameter `Tree` isolates the three properties needed from the
immediate-child relation of the structural parser.
-/
namespace SIT.ModelMark
open Semantics RingOps UniformB
open Param (Model Ctx WFun Fun)

abbrev Path := List Bool

def paths : Nat → List Path
  | 0 => [[]]
  | d+1 => [] :: ((paths d).map (false :: ·) ++ (paths d).map (true :: ·))

@[simp] theorem mem_paths {d : Nat} {s : Path} : s ∈ paths d ↔ s.length ≤ d := by
  induction d generalizing s with
  | zero => simp [paths]
  | succ d ih =>
    cases s with
    | nil => simp [paths]
    | cons i s => cases i <;> simp [paths,ih]

/-- The extra numerical parameter bounds syntax certificates. -/
structure Tree where
  child : ∀ m : Model, m.D → Bool → m.R.Word → m.R.Word → Prop
  functional : ∀ {m t i a b c}, child m t i a b → child m t i a c → b = c
  shorter : ∀ {m t i a b}, child m t i a b → m.R.LT b.scale a.scale
  defined : ∀ {Γ : Ctx} {n : Fun Γ} {a b : WFun Γ} i, Constants Γ → Num Γ n →
    WNum Γ a → WNum Γ b → Pred Γ (fun m x => child m (n m x) i (a m x) (b m x))

namespace Tree
variable (T : Tree) (m : Model) (t : m.D)

def reach : Path → m.R.Word → m.R.Word → Prop
  | [], a, b => a = b
  | i :: s, a, b => ∃ u, T.child m t i a u ∧ reach s u b

def slot (p : m.R.Word) (s : Path) (r b : m.R.Word) : Prop :=
  ∃ a, (m.R.stream m.ind).segment p r a ∧ T.reach m t s a b

def hits (p : m.R.Word) (s : Path) (b : m.R.Word) : Prop :=
  ∃ r, T.slot m t p s r b

def marked (p : m.R.Word) (d : Nat) (b : m.R.Word) : Prop :=
  ∃ s ∈ paths d, T.hits m t p s b

variable {T m t} {a b c p r : m.R.Word} {s : Path} {i : Bool} {d : Nat}

theorem reach_unique (h : T.reach m t s a b) (h' : T.reach m t s a c) : b = c := by
  induction s generalizing a with
  | nil => exact Eq.trans (Eq.symm h) h'
  | cons i s ih =>
    obtain ⟨x,hx,hb⟩ := h
    obtain ⟨y,hy,hc⟩ := h'
    cases T.functional hx hy
    exact ih hb hc

theorem reach_le (h : T.reach m t s a b) : m.M.le b.scale a.scale := by
  induction s generalizing a with
  | nil =>
    cases (show a = b from h)
    exact m.R.refl _
  | cons i s ih =>
    obtain ⟨_,hx,hb⟩ := h
    exact m.R.trans (ih hb) (m.R.le_of_lt (T.shorter hx))

theorem reach_child (h : T.reach m t s a b) (h' : T.child m t i b c) :
    T.reach m t (s ++ [i]) a c := by
  induction s generalizing a with
  | nil =>
    cases (show a = b from h)
    exact ⟨c,h',rfl⟩
  | cons j s ih =>
    obtain ⟨x,hx,hb⟩ := h
    exact ⟨x,hx,ih hb⟩

theorem prefix_bound (h : T.slot m t p s r b) : m.M.le r.scale p.scale := by
  obtain ⟨a,hr,_⟩ := h
  exact Local.prefix_le (m := m) hr

theorem slot_bound (h : T.slot m t p s r b) : m.M.le b.scale p.scale := by
  obtain ⟨a,hr,hb⟩ := h
  exact m.R.trans (reach_le hb) (Local.member_le (m := m) ⟨r,hr⟩)

theorem marked_bound (h : T.marked m t p d b) : m.M.le b.scale p.scale := by
  obtain ⟨_,_,_,he⟩ := h
  exact slot_bound he

theorem marked_root (T : Tree) (t : m.D) (d : Nat) (h : (m.R.stream m.ind).member p a) :
    T.marked m t p d a := by
  obtain ⟨r,hr⟩ := h
  exact ⟨[],mem_paths.mpr (Nat.zero_le _),r,a,hr,rfl⟩

theorem marked_mono {e : Nat} (h : T.marked m t p d b) (hd : d ≤ e) :
    T.marked m t p e b := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,mem_paths.mpr (Nat.le_trans (mem_paths.mp hs) hd),he⟩

/-- Depth `d+1` supplies all the children of the marked words at depth
`d`, even if marking was triggered by a different occurrence. -/
theorem marked_child (h : T.marked m t p d b) (hc : T.child m t i b c) :
    T.marked m t p (d+1) c := by
  obtain ⟨s,hs,r,a,hr,hb⟩ := h
  exact ⟨s ++ [i],mem_paths.mpr (by simpa using Nat.succ_le_succ (mem_paths.mp hs)),
    r,a,hr,reach_child hb hc⟩

variable {Γ : Ctx} {w x y : WFun Γ} {n : Fun Γ}

theorem reach_def (T : Tree) (s : Path) (k : Constants Γ) (hn : Num Γ n)
    (hx : WNum Γ x) (hy : WNum Γ y) :
    Pred Γ (fun m e => T.reach m (n m e) s (x m e) (y m e)) := by
  induction s generalizing Γ with
  | nil => exact hx.eq hy
  | cons i s ih =>
    refine Pred.congr (p := fun m e => ∃ u : m.R.Word, m.M.le u.scale (x m e).scale ∧
      T.child m (n m e) i (x m e) u ∧ T.reach m (n m e) s u (y m e)) ?_ ?_
    · apply Pred.exWord k hx.scale
      intro Δ ρ f u hu
      exact (T.defined i (k.lift f) (hn.lift f) (hx.lift f) hu).and
        (ih (k.lift f) (hn.lift f) hu (hy.lift f))
    · intro m e
      exact ⟨fun ⟨u,_,h⟩ => ⟨u,h⟩,
        fun ⟨u,hu,h⟩ => ⟨u,m.R.le_of_lt (T.shorter hu),hu,h⟩⟩

theorem slot_def (T : Tree) (s : Path) (k : Constants Γ) (hn : Num Γ n)
    (hw : WNum Γ w) (hx : WNum Γ x) (hy : WNum Γ y) :
    Pred Γ (fun m e => T.slot m (n m e) (w m e) s (x m e) (y m e)) := by
  refine Pred.congr (p := fun m e => ∃ u : m.R.Word, m.M.le u.scale (w m e).scale ∧
    (m.R.stream m.ind).segment (w m e) (x m e) u ∧ T.reach m (n m e) s u (y m e)) ?_ ?_
  · apply Pred.exWord k hw.scale
    intro Δ ρ f u hu
    exact ((hw.lift f).segment (hx.lift f) hu (k.lift f)).and
      (T.reach_def s (k.lift f) (hn.lift f) hu (hy.lift f))
  · intro m e
    exact ⟨fun ⟨u,_,h⟩ => ⟨u,h⟩,fun ⟨u,hu,h⟩ =>
      ⟨u,Local.member_le (m := m) ⟨_,hu⟩,hu,h⟩⟩

theorem hits_def (T : Tree) (s : Path) (k : Constants Γ) (hn : Num Γ n)
    (hw : WNum Γ w) (hy : WNum Γ y) :
    Pred Γ (fun m e => T.hits m (n m e) (w m e) s (y m e)) := by
  refine Pred.congr (p := fun m e => ∃ u : m.R.Word, m.M.le u.scale (w m e).scale ∧
    T.slot m (n m e) (w m e) s u (y m e)) ?_ ?_
  · apply Pred.exWord k hw.scale
    intro Δ ρ f u hu
    exact T.slot_def s (k.lift f) (hn.lift f) (hw.lift f) hu (hy.lift f)
  · intro m e
    exact ⟨fun ⟨u,_,h⟩ => ⟨u,h⟩,fun ⟨u,h⟩ => ⟨u,prefix_bound h,h⟩⟩

theorem some_def (T : Tree) (ss : List Path) (k : Constants Γ) (hn : Num Γ n)
    (hw : WNum Γ w) (hy : WNum Γ y) :
    Pred Γ (fun m e => ∃ s ∈ ss, T.hits m (n m e) (w m e) s (y m e)) := by
  induction ss with
  | nil => exact (hw.eq hw).neg.congr (by simp)
  | cons s ss ih => exact ((T.hits_def s k hn hw hy).or ih).congr (by simp)

theorem marked_def (T : Tree) (d : Nat) (k : Constants Γ) (hn : Num Γ n)
    (hw : WNum Γ w) (hy : WNum Γ y) :
    Pred Γ (fun m e => T.marked m (n m e) (w m e) d (y m e)) :=
  T.some_def (paths d) k hn hw hy

end Tree
end SIT.ModelMark
