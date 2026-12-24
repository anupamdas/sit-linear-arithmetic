import SIT.FragCalcModelBlocks
import SIT.FragModalReplay

/-!
# A finite library for chronological replay

Each entry is a fixed Hilbert proof template, valid also on nonstandard
words. The caller has to match the axiom, generalization and cache goals
to entries, with bounded arguments and already available premises. The
single exponent is obtained before choosing the model or the proof.
-/

namespace SIT.FragModal.Replay
open FragCalc.Stable Model FragCheck.Pattern
open Patterns (chain)

variable {T : Theory} {m : Model T} {hp : T.Positive} {g : Syntax m}

structure Rule (hp : T.Positive) where
  alphabet : Type
  premises : List (Form alphabet)
  goal : Form alphabet
  proof : Fits hp.hasWords (chain premises goal)

def Rule.Match (e : Rule hp) (g : Syntax m) (C D : Nat) (q a y : m.R.Word) :=
  ∃ f : e.alphabet → m.R.Word, (∀ i, g.form (f i)) ∧
    (∀ i, (m.stream hp).clean (f i)) ∧
    (∀ i, m.M.le (f i).scale (power m.R (weight m a) (C+1))) ∧
    print hp f e.goal = y ∧ ∀ B ∈ e.premises,
      Available hp (g.labels hp) D q a (print hp f B)

def Hit (es : List (Rule hp)) (g : Syntax m) (C D : Nat) (q a y : m.R.Word) :=
  ∃ e ∈ es, e.Match g C D q a y

def UniformRate (es : List (Rule hp)) (C D K : Nat) :=
  ∀ {m : Model T} {g : Syntax m}, Closed hp g → ∀ {q a y : m.R.Word},
    Good hp (g.labels hp) q → Hit es g C D q a y → Emits hp (g.labels hp) K q a y

theorem finite_rate (es : List (Rule hp)) (C D : Nat) : ∃ K, UniformRate es C D K := by
  induction es with
  | nil =>
    refine ⟨0,?_⟩
    intro m g c q a y _ h
    simp [Hit] at h
  | cons e es ih =>
    obtain ⟨k,hk⟩ := e.proof.emit (hp := hp) C D
    obtain ⟨l,hl⟩ := ih
    refine ⟨k+l,?_⟩
    intro m g c q a y hq h
    obtain ⟨i,hi,he⟩ := h
    rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨f,hf,hc,hs,rfl,hp⟩ := he
      exact (hk c hq hf hc hs hp).raise (Nat.le_add_right _ _)
    · exact (hl c hq ⟨i,hi,he⟩).raise (Nat.le_add_left _ _)

/-- All sizes and matches refer to literal input and output words.
    The split condition need only hold between actual input lines. -/
structure Matches (es : List (Rule hp)) (g : Syntax m) (f : m.R.Word → m.R.Word)
    (C D B : Nat) (p s : m.R.Word) : Prop where
  form : ∀ a, (m.stream hp).member p a → g.form (f a) ∧ (m.stream hp).clean (f a) ∧
    m.M.le (weight m (f a)) (power m.R (weight m a) B)
  split : ∀ a b c d, (m.stream hp).member p a → (m.stream hp).member p c →
    (m.stream hp).cat a b = (m.stream hp).cat c d → a = c ∧ b = d
  ax : ∀ a u, (m.stream hp).member p a → g.ax hp a → Pref hp s u →
    Good hp (g.labels hp) u → Hit es g C D u a (f a)
  gen : ∀ a u v b, (m.stream hp).member p a → g.name v → (m.stream hp).member p b →
    a = (m.stream hp).cat (g.labels hp).allTag ((m.stream hp).cat v b) →
    Pref hp s u → Good hp (g.labels hp) u →
    (m.stream hp).member u (f b) → Hit es g C D u a (f a)
  attach : ∀ u a b, (m.stream hp).member p (arrow hp (g.labels hp) a b) →
    (m.stream hp).member p a → (m.stream hp).member p b →
    Pref hp s u → Good hp (g.labels hp) u →
    (m.stream hp).member u (f (arrow hp (g.labels hp) a b)) →
    Hit es g C D u (arrow hp (g.labels hp) a b) (arrow hp (g.labels hp) (f a) (f b))

theorem Matches.templates {es : List (Rule hp)} {C D B K : Nat}
    {f : m.R.Word → m.R.Word} {p s : m.R.Word}
    (h : Matches es g f C D B p s) (c : Closed hp g) (rate : UniformRate es C D K) :
    Templates hp (g.labels hp) f (K+B) p s where
  form a ha := by
    obtain ⟨hf,hc,hw⟩ := h.form a ha
    have he := power_le_power ((m.stream hp).cat a (m.stream hp).sep) (Nat.le_add_left B K)
    exact ⟨hf,hc,m.R.trans hw he⟩
  split := h.split
  ax a u ha hx e ok := (rate c ok (h.ax a u ha hx e ok)).raise (Nat.le_add_right _ _)
  gen a u v b ha hv hb he e ok hm :=
    (rate c ok (h.gen a u v b ha hv hb he e ok hm)).raise (Nat.le_add_right _ _)
  attach u a b hi ha hb e ok hm :=
    (rate c ok (h.attach u a b hi ha hb e ok hm)).raise (Nat.le_add_right _ _)

theorem library_bound (es : List (Rule hp)) (C D B : Nat) :
    ∃ J, ∀ {m : Model T} {g : Syntax m} {f : m.R.Word → m.R.Word} {p s : m.R.Word},
      Closed hp g → Matches es g f C D B p s → Templates hp (g.labels hp) f J p s := by
  obtain ⟨K,hK⟩ := finite_rate es C D
  refine ⟨K+B,?_⟩
  intro m g f p s c h
  exact h.templates c hK

end SIT.FragModal.Replay
