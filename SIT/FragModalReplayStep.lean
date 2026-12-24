import SIT.FragModalReplayState

/-!
# Printing and reusing lifted implication lines in a fragment

The assumptions on templates refer only to individual occurrences and
the initial certificate prefix. Replaying MP appends one ordinary line,
independent of how long its major premise was.
-/
namespace SIT.FragModal.Replay

variable {T : Theory} {m : Model T} (pos : T.Positive)
variable {L : Lines.Labels m.R.Word} {f : m.R.Word → m.R.Word}
    {p r s q u a b c : m.R.Word} {C : Nat}

local infixr:70 " ⋄ " => FragWord.Word.cat (m.weak pos)

def weight (m : Model T) (a : m.R.Word) := m.R.mulFn a.scale (m.R.emb 16)

def growth (C : Nat) (q a : m.R.Word) :=
  m.R.mulFn q.scale (power m.R (weight m a) C)

def Emits (L : Lines.Labels m.R.Word) (C : Nat) (q a x : m.R.Word) :=
  ∃ u, Pref pos q u ∧ Good pos L u ∧ (m.stream pos).member u x ∧ m.M.le u.scale (growth C q a)

/-- Each rule template can read the entire initial certificate proof.
The prefix-free property is only needed for pairs of formula words
which actually occur as proof lines. -/
structure Templates (L : Lines.Labels m.R.Word) (f : m.R.Word → m.R.Word)
    (C : Nat) (p s : m.R.Word) : Prop where
  form : ∀ a, (m.stream pos).member p a → L.form (f a) ∧
    (m.stream pos).clean (f a) ∧
    m.M.le (weight m (f a)) (power m.R (weight m a) C)
  split : ∀ a b c d, (m.stream pos).member p a → (m.stream pos).member p c →
    a ⋄ b = c ⋄ d → a = c ∧ b = d
  ax : ∀ a q, (m.stream pos).member p a → L.ax a → Pref pos s q → Good pos L q →
    Emits pos L C q a (f a)
  gen : ∀ a q v b, (m.stream pos).member p a → L.name v →
    (m.stream pos).member p b → a = L.allTag ⋄ v ⋄ b → Pref pos s q → Good pos L q →
    (m.stream pos).member q (f b) → Emits pos L C q a (f a)
  attach : ∀ q a b, (m.stream pos).member p (arrow pos L a b) →
    (m.stream pos).member p a → (m.stream pos).member p b →
    Pref pos s q → Good pos L q → (m.stream pos).member q (f (arrow pos L a b)) →
    Emits pos L C q (arrow pos L a b) (arrow pos L (f a) (f b))

variable {pos}

theorem push_scale (q a : m.R.Word) :
    ((m.stream pos).push q a).scale = m.R.mulFn q.scale (weight m a) :=
  m.R.mul_assoc _ _ _

/-- Exact MP, using the cached major implication and a single copy
of the lifted conclusion. -/
theorem append_mp (h : Templates pos L f C p s) (ha : (m.stream pos).member p a)
    (hq : Good pos L q) (hb : (m.stream pos).member q (f b))
    (hi : (m.stream pos).member q (arrow pos L (f b) (f a))) :
    let S := m.stream pos
    S.accept L (S.push q (f a)) (f a) ∧
      m.M.le (S.push q (f a)).scale (growth C q a) := by
  obtain ⟨hf,hc,hw⟩ := h.form a ha
  refine ⟨(m.stream pos).accept_snoc L hq hc
    ⟨hf,Or.inr (Or.inl ⟨f b,hb,hi⟩)⟩,?_⟩
  rw [push_scale]
  exact m.R.mul_le_mul_left _ hw

theorem emit (h : Templates pos L f C p s)
    (ha : (m.stream pos).member p a) (hr : Pref pos r p)
    (ok : (m.stream pos).ok L r a) (hs : State pos L f (C+C) p s r q) :
    Emits pos L C q a (f a) := by
  let S := m.stream pos
  rcases ok.2 with hx | ⟨b,hb,hi⟩ | ⟨v,b,hv,hb,e⟩
  · exact h.ax _ q ha hx hs.1 hs.2.1
  · have lift := hs.2.2.1
    have hmaj := lift.2 b (Pref.member hr hb) a ha hi
    obtain ⟨g,le⟩ := append_mp h ha hs.2.1 (lift.1 b hb) hmaj
    exact ⟨_,push_pref _ _,g.1,S.accept_member L g,le⟩
  · exact h.gen _ q v b ha hv (Pref.member hr hb) e hs.1 hs.2.1 (hs.2.2.1.1 b hb)

variable (pos) in
def Cached (L : Lines.Labels m.R.Word) (f : m.R.Word → m.R.Word)
    (p q a : m.R.Word) :=
  let S := m.stream pos
  ∀ b c, S.member p b → S.member p c → arrow pos L b c = a → S.member q (arrow pos L (f b) (f c))

include pos in
theorem growth_ge (C : Nat) (u a : m.R.Word) : m.M.le u.scale (growth C u a) := by
  exact m.R.le_mul_of_pos_right _ (power_pos (a ⋄ (m.stream pos).sep) C)

theorem cache (h : Templates pos L f C p s)
    (ha : (m.stream pos).member p a) (hs : Pref pos s u) (hu : Good pos L u)
    (hf : (m.stream pos).member u (f a)) :
    ∃ v, Pref pos u v ∧ Good pos L v ∧ Cached pos L f p v a ∧ m.M.le v.scale (growth C u a) := by
  let S := m.stream pos
  by_cases ex : ∃ b c, S.member p b ∧ S.member p c ∧ arrow pos L b c = a
  · obtain ⟨b,c,hb,hc,rfl⟩ := ex
    obtain ⟨v,hv,hg,hm,le⟩ := h.attach u b c ha hb hc hs hu hf
    refine ⟨v,hv,hg,?_,le⟩
    intro x y hx _ he
    obtain ⟨rfl,rfl⟩ := h.split x y b c hx hb (S.leftCancel he)
    exact hm
  · exact ⟨u,Pref.refl _,hu,fun b c hb hc he => (ex ⟨b,c,hb,hc,he⟩).elim,growth_ge (pos := pos) _ _ _⟩

theorem covers_push (hs : Covers pos L f p r q)
    (hr : (m.stream pos).breakAt r) (ha : (m.stream pos).clean a)
    (he : Pref pos q u) (hm : (m.stream pos).member u (f a)) (hc : Cached pos L f p u a) :
    Covers pos L f p ((m.stream pos).push r a) u := by
  let S := m.stream pos
  constructor
  · intro b hb
    rcases (S.member_snoc_iff hr ha).mp hb with hb | rfl
    · exact Pref.member he (hs.1 _ hb)
    · exact hm
  · intro b hb c hc' hbc
    rcases (S.member_snoc_iff hr ha).mp hbc with hbc | e
    · exact Pref.member he (hs.2 _ hb _ hc' hbc)
    · exact hc b c hb hc' e

theorem pay {v : m.R.Word} (hq : m.M.le q.scale (limit (C+C) s r))
    (hu : m.M.le u.scale (growth C q a)) (hv : m.M.le v.scale (growth C u a)) :
    m.M.le v.scale (limit (C+C) s ((m.stream pos).push r a)) := by
  unfold limit growth at *
  rw [push_scale, power_mul_dist,← m.R.mul_assoc,power_add m.R (weight m a) C C]
  refine m.R.trans hv (m.R.trans (m.R.mul_le_mul_right _ hu) ?_)
  rw [m.R.mul_assoc q.scale]
  exact m.R.mul_le_mul_right _ hq

theorem extend (h : Templates pos L f C p s)
    (hp : Good pos L p) (hr : (m.stream pos).breakAt r)
    (ha : (m.stream pos).clean a) (he : Pref pos ((m.stream pos).push r a) p)
    (hs : State pos L f (C+C) p s r q) :
    ∃ v, State pos L f (C+C) p s ((m.stream pos).push r a) v := by
  let S := m.stream pos
  have seg : S.segment p r a := by
    obtain ⟨w,hw⟩ := he
    exact ⟨hr,ha,w,hw⟩
  have hm : S.member p a := ⟨r,seg⟩
  obtain ⟨u,eu,gu,mu,bu⟩ := emit h hm (Pref.trans (push_pref r a) he) (hp.2 _ _ seg) hs
  obtain ⟨v,ev,gv,mv,bv⟩ := cache h hm (Pref.trans hs.1 eu) gu mu
  exact ⟨v,Pref.trans hs.1 (Pref.trans eu ev),gv,
    covers_push hs.2.2.1 hr ha (Pref.trans eu ev) (Pref.member ev mu) mv,
    pay hs.2.2.2 bu bv⟩

end SIT.FragModal.Replay
