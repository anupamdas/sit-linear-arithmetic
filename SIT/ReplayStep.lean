import SIT.ReplayState

/-!
# Replaying a line and paying once for its cached implication

A template extends the actual ordinary Hilbert output word. Only
axioms, generalization and attachment of an implication need templates.
The modus ponens branch uses exactly one new ordinary line.
-/

namespace SIT.WordReplay
open Semantics RingOps Scan
open Param (Model)

variable {m : Model} {L : Lines.Labels m.R.Word} {f : m.R.Word → m.R.Word}
    {p r s q u a b c : m.R.Word} {C : Nat}

abbrev Good (L : Lines.Labels m.R.Word) (q : m.R.Word) :=
  (m.R.stream m.ind).good ((m.R.stream m.ind).ok L) q

def growth (C : Nat) (q a : m.R.Word) :=
  m.R.mulFn q.scale (power m (ModelMark.weight m a) C)

def Emits (L : Lines.Labels m.R.Word) (C : Nat) (q a x : m.R.Word) :=
  ∃ u, Pref q u ∧ Good L u ∧ (m.R.stream m.ind).member u x ∧ m.M.le u.scale (growth C q a)

/-- Each rule template can read the entire initial certificate proof.
The prefix-free property is only needed for pairs of formula words
which actually occur as proof lines. -/
structure Templates (L : Lines.Labels m.R.Word) (f : m.R.Word → m.R.Word)
    (C : Nat) (p s : m.R.Word) : Prop where
  form : ∀ a, (m.R.stream m.ind).member p a → L.form (f a) ∧
    (m.R.stream m.ind).clean (f a) ∧
    m.M.le (ModelMark.weight m (f a)) (power m (ModelMark.weight m a) C)
  split : ∀ a b c d, (m.R.stream m.ind).member p a → (m.R.stream m.ind).member p c →
    a ⋄ b = c ⋄ d → a = c ∧ b = d
  ax : ∀ a q, (m.R.stream m.ind).member p a → L.ax a → Pref s q → Good L q →
    Emits L C q a (f a)
  gen : ∀ a q v b, (m.R.stream m.ind).member p a → L.name v →
    (m.R.stream m.ind).member p b → a = L.allTag ⋄ v ⋄ b → Pref s q → Good L q →
    (m.R.stream m.ind).member q (f b) → Emits L C q a (f a)
  attach : ∀ q a b, (m.R.stream m.ind).member p (arrow L a b) →
    (m.R.stream m.ind).member p a → (m.R.stream m.ind).member p b →
    Pref s q → Good L q → (m.R.stream m.ind).member q (f (arrow L a b)) →
    Emits L C q (arrow L a b) (arrow L (f a) (f b))

theorem push_scale (q a : m.R.Word) :
    ((m.R.stream m.ind).push q a).scale = m.R.mulFn q.scale (ModelMark.weight m a) :=
  m.R.mul_assoc _ _ _

/-- Exact MP, using the cached major implication and a single copy
of the lifted conclusion. -/
theorem append_mp (h : Templates L f C p s) (ha : (m.R.stream m.ind).member p a)
    (hq : Good L q) (hb : (m.R.stream m.ind).member q (f b))
    (hi : (m.R.stream m.ind).member q (arrow L (f b) (f a))) :
    let S := m.R.stream m.ind
    S.accept L (S.push q (f a)) (f a) ∧
      m.M.le (S.push q (f a)).scale (growth C q a) := by
  obtain ⟨hf,hc,hw⟩ := h.form a ha
  refine ⟨(m.R.stream m.ind).accept_snoc L hq hc
    ⟨hf,Or.inr (Or.inl ⟨f b,hb,hi⟩)⟩,?_⟩
  rw [push_scale]
  exact m.R.mul_le_mul_left _ hw

theorem emit (h : Templates L f C p s)
    (ha : (m.R.stream m.ind).member p a) (hr : Pref r p)
    (ok : (m.R.stream m.ind).ok L r a) (hs : State L f (C+C) p s r q) :
    Emits L C q a (f a) := by
  let S := m.R.stream m.ind
  rcases ok.2 with hx | ⟨b,hb,hi⟩ | ⟨v,b,hv,hb,e⟩
  · exact h.ax _ q ha hx hs.1 hs.2.1
  · have lift := hs.2.2.1
    have hmaj := lift.2 b (pref_member hr hb) a ha hi
    obtain ⟨g,le⟩ := append_mp h ha hs.2.1 (lift.1 b hb) hmaj
    exact ⟨_,push_pref _ _,g.1,S.accept_member L g,le⟩
  · exact h.gen _ q v b ha hv (pref_member hr hb) e hs.1 hs.2.1 (hs.2.2.1.1 b hb)

def Cached (L : Lines.Labels m.R.Word) (f : m.R.Word → m.R.Word)
    (p q a : m.R.Word) :=
  let S := m.R.stream m.ind
  ∀ b c, S.member p b → S.member p c → arrow L b c = a → S.member q (arrow L (f b) (f c))

theorem growth_ge (C : Nat) (u a : m.R.Word) : m.M.le u.scale (growth C u a) := by
  have hw := ModelMark.word_one (m := m) (a ⋄ (m.R.stream m.ind).sep)
  have e := m.R.mul_le_mul_left u.scale (ModelMark.power_ge_one hw C)
  rw [m.R.mul_one] at e
  exact e

theorem cache (h : Templates L f C p s)
    (ha : (m.R.stream m.ind).member p a) (hs : Pref s u) (hu : Good L u)
    (hf : (m.R.stream m.ind).member u (f a)) :
    ∃ v, Pref u v ∧ Good L v ∧ Cached L f p v a ∧ m.M.le v.scale (growth C u a) := by
  let S := m.R.stream m.ind
  by_cases ex : ∃ b c, S.member p b ∧ S.member p c ∧ arrow L b c = a
  · obtain ⟨b,c,hb,hc,rfl⟩ := ex
    obtain ⟨v,hv,hg,hm,le⟩ := h.attach u b c ha hb hc hs hu hf
    refine ⟨v,hv,hg,?_,le⟩
    intro x y hx _ he
    obtain ⟨rfl,rfl⟩ := h.split x y b c hx hb (S.leftCancel he)
    exact hm
  · exact ⟨u,Pref.refl _,hu,fun b c hb hc he => (ex ⟨b,c,hb,hc,he⟩).elim,growth_ge _ _ _⟩

theorem covers_push (hs : Covers L f p r q)
    (hr : (m.R.stream m.ind).breakAt r) (ha : (m.R.stream m.ind).clean a)
    (he : Pref q u) (hm : (m.R.stream m.ind).member u (f a)) (hc : Cached L f p u a) :
    Covers L f p ((m.R.stream m.ind).push r a) u := by
  let S := m.R.stream m.ind
  constructor
  · intro b hb
    rcases (S.member_snoc_iff hr ha).mp hb with hb | rfl
    · exact pref_member he (hs.1 _ hb)
    · exact hm
  · intro b hb c hc' hbc
    rcases (S.member_snoc_iff hr ha).mp hbc with hbc | e
    · exact pref_member he (hs.2 _ hb _ hc' hbc)
    · exact hc b c hb hc' e

theorem pay {v : m.R.Word} (hq : m.M.le q.scale (limit (C+C) s r))
    (hu : m.M.le u.scale (growth C q a)) (hv : m.M.le v.scale (growth C u a)) :
    m.M.le v.scale (limit (C+C) s ((m.R.stream m.ind).push r a)) := by
  unfold limit growth at *
  rw [push_scale, ModelMark.power_mul_dist,← m.R.mul_assoc,ModelMark.power_add m (ModelMark.weight m a) C C]
  refine m.R.trans hv (m.R.trans (m.R.mul_le_mul_right _ hu) ?_)
  rw [m.R.mul_assoc q.scale]
  exact m.R.mul_le_mul_right _ hq

theorem extend (h : Templates L f C p s)
    (hp : Good L p) (hr : (m.R.stream m.ind).breakAt r)
    (ha : (m.R.stream m.ind).clean a) (he : Pref ((m.R.stream m.ind).push r a) p)
    (hs : State L f (C+C) p s r q) :
    ∃ v, State L f (C+C) p s ((m.R.stream m.ind).push r a) v := by
  let S := m.R.stream m.ind
  have seg : S.segment p r a := by
    obtain ⟨w,hw⟩ := he
    exact ⟨hr,ha,w,hw⟩
  have hm : S.member p a := ⟨r,seg⟩
  obtain ⟨u,eu,gu,mu,bu⟩ := emit h hm (trans (push_pref r a) he) (hp.2 _ _ seg) hs
  obtain ⟨v,ev,gv,mv,bv⟩ := cache h hm (trans hs.1 eu) gu mu
  exact ⟨v,trans hs.1 (trans eu ev),gv,
    covers_push hs.2.2.1 hr ha (trans eu ev) (pref_member ev mu) mv,
    pay hs.2.2.2 bu bv⟩

end SIT.WordReplay
