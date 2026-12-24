import Bridge.Label
import Bridge.Coverage

/-!
# Validating the chronological proof and its cached major premises

Premises already present in the preceding prefix cost nothing to read.
The MP case appends just the lifted conclusion. A cache belongs to
the printed implication, independently of how many later uses it has.
-/
namespace SIT.Sharp.Recast.Chronological
open FragDef Semantics Grammar
noncomputable section
variable {m : World} {p r q u v a b : m.R.Word} {f : Map m}

abbrev L (m : World) := Recast.labels m

theorem member_extend (h : Pref q v) (ha : m.stream.member q a) : m.stream.member v a := by
  obtain ⟨_,rfl⟩ := h
  exact m.stream.member_left ha

theorem before (h : m.stream.segment p r a) : Pref r p := by
  obtain ⟨_,_,v,rfl⟩ := h
  exact (((Pref.refl _).extend _).extend _).extend _

theorem form_of_member (hp : ValidPrefix p) (h : m.stream.member p a) :
    tallies.form m a := by
  obtain ⟨r,s⟩ := h
  exact (hp.2 _ _ s).1

theorem covers_empty (f : Map m) (p q : m.R.Word) :
    Covers f p m.stream.empty q := by
  have empty : ∀ a, ¬m.stream.member m.stream.empty a :=
    fun _ ⟨_,s⟩ => m.stream.no_segment_empty s
  exact ⟨fun _ _ h => (empty _ h).elim,fun _ _ _ _ h => (empty _ h).elim⟩

theorem Covers.append_mp (h : Covers f p r q) (hq : ValidPrefix q)
    (ha : m.stream.member p a) (hf : tallies.form m (f a)) (rp : Pref r p)
    (hb : m.stream.member r b) (hi : m.stream.member r (arrow b a)) :
    m.stream.accept (L m) (m.stream.push q (f a)) (f a) :=
  m.stream.accept_snoc (L m) hq hf.1.1.clean
    ⟨hf,.inr (.inl ⟨f b,h.1 b (member_extend rp hb) hb,
      h.2 b (member_extend rp hb) a ha hi⟩)⟩

def Cached (f : Map m) (p q a : m.R.Word) :=
  ∀ b c, m.stream.member p b → m.stream.member p c → arrow b c = a →
    m.stream.member q (arrow (f b) (f c))

theorem cache_unique (hp : ValidPrefix p) (hb : m.stream.member p b)
    (h : m.stream.member q (arrow (f b) (f a))) : Cached f p q (arrow b a) := by
  intro x y hx _ e
  have hx' := form_of_member hp hx
  have hb' := form_of_member hp hb
  obtain ⟨rfl,rfl⟩ := hx'.1.1.prefix hb'.1.1 (m.stream.leftCancel e)
  exact h

theorem Covers.push (h : Covers f p r q) (s : m.stream.segment p r a) (e : Pref q v)
    (lifted : m.stream.member v (f a)) (cache : Cached f p v a) :
    Covers f p (m.stream.push r a) v := by
  constructor
  · intro b hb k
    rcases (m.stream.member_snoc_iff s.1 s.2.1).mp k with k|rfl
    · exact member_extend e (h.1 _ hb k)
    exact lifted
  · intro b hb c hc k
    rcases (m.stream.member_snoc_iff s.1 s.2.1).mp k with k|eq
    · exact member_extend e (h.2 _ hb _ hc k)
    exact cache b c hb hc eq

/-- A finished first part of the output block has printed the lift. -/
structure Emitted (f : Map m) (q a u : m.R.Word) : Prop where
  pref : Pref q u
  valid : ValidPrefix u
  line : m.stream.member u (f a)

theorem Covers.emit_mp (h : Covers f p r q) (hq : ValidPrefix q)
    (s : m.stream.segment p r a) (hf : tallies.form m (f a))
    (hb : m.stream.member r b) (hi : m.stream.member r (arrow b a)) :
    Emitted f q a (m.stream.push q (f a)) := by
  have done := h.append_mp hq ⟨r,s⟩ hf (before s) hb hi
  exact ⟨((Pref.refl _).extend _).extend _,done.1,m.stream.accept_member _ done⟩

/-- A block follows a single selected justification. Distinct valid
justifications for the same line can have different output layouts. -/
inductive Action (f : Map m) (mid : m.R.Word → m.R.Word → m.R.Word → Prop)
    (r a q : m.R.Word) : Prop where
  | ax (h : (L m).ax a) (emit : ∃ u, mid r a u ∧ Emitted f q a u)
  | gen (v b : m.R.Word) (hv : (L m).name v) (hb : m.stream.member r b)
      (e : a = m.R.word [.all] ⋄ v ⋄ b)
      (emit : m.stream.member q (f b) → ∃ u, mid r a u ∧ Emitted f q a u)
  | mp (b : m.R.Word) (hb : m.stream.member r b) (hi : m.stream.member r (arrow b a))
      (loc : mid r a (m.stream.push q (f a)))

/-- One cell range per source line, with a possible cache suffix.
The relations identify cuts in an already printed output word. -/
structure Blocks (p out : m.R.Word) (f : Map m) (atCut : m.R.Word → m.R.Word → Prop)
    (mid : m.R.Word → m.R.Word → m.R.Word → Prop) : Prop where
  form : ∀ a, m.stream.member p a → tallies.form m (f a)
  action : ∀ r a q, m.stream.segment p r a → atCut r q → ValidPrefix q →
    m.stream.ok (L m) r a → Action f mid r a q
  cache : ∀ r a u, m.stream.segment p r a → mid r a u → ValidPrefix u → m.stream.member u (f a) →
    ∀ b c, m.stream.member p b → m.stream.member p c → arrow b c = a →
      ∃ v, Pref u v ∧ Pref v out ∧ atCut (m.stream.push r a) v ∧ ValidPrefix v ∧
        m.stream.member v (arrow (f b) (f c))
  skip : ∀ r a u, m.stream.segment p r a → mid r a u → ValidPrefix u → m.stream.member u (f a) →
    (¬ ∃ b c, m.stream.member p b ∧ m.stream.member p c ∧ arrow b c = a) →
      Pref u out ∧ atCut (m.stream.push r a) u

variable {out : m.R.Word} {atCut : m.R.Word → m.R.Word → Prop}
    {mid : m.R.Word → m.R.Word → m.R.Word → Prop}

theorem Blocks.emit (h : Blocks p out f atCut mid) (hp : ValidPrefix p)
    (s : m.stream.segment p r a) (hq : ValidPrefix q)
    (k : atCut r q) (c : Covers f p r q) :
    ∃ u, mid r a u ∧ Emitted f q a u := by
  cases h.action r a q s k hq (hp.2 r a s) with
  | ax _ emit => exact emit
  | gen _ b _ hb _ emit => exact emit (c.1 b (member_extend (before s) hb) hb)
  | mp b hb hi loc => exact ⟨_,loc,c.emit_mp hq s (h.form _ ⟨_,s⟩) hb hi⟩

theorem Blocks.step (h : Blocks p out f atCut mid) (hp : ValidPrefix p)
    (s : m.stream.segment p r a) (hq : ValidPrefix q) (k : atCut r q) (c : Covers f p r q) :
    Checkpoint out (fun v => atCut (m.stream.push r a) v ∧ Covers f p (m.stream.push r a) v) := by
  obtain ⟨u,loc,proof⟩ := h.emit hp s hq k c
  by_cases havePair : ∃ b d, m.stream.member p b ∧ m.stream.member p d ∧ arrow b d = a
  · obtain ⟨b,d,hb,hd,eq⟩ := havePair
    obtain ⟨v,uv,vo,next,valid,cache⟩ := h.cache r a u s loc proof.valid proof.line b d hb hd eq
    have qu : Pref q v := by obtain ⟨_,rfl⟩ := uv; exact proof.pref.extend _
    refine ⟨v,vo,valid,next,c.push s qu (member_extend uv proof.line) ?_⟩
    rw [← eq]
    exact cache_unique hp hb cache
  · obtain ⟨uo,next⟩ := h.skip r a u s loc proof.valid proof.line havePair
    exact ⟨u,uo,proof.valid,next,c.push s proof.pref proof.line
      (fun b d hb hd e => (havePair ⟨b,d,hb,hd,e⟩).elim)⟩

end
end SIT.Sharp.Recast.Chronological
