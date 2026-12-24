import Std

/-!
# Proof lines in an abstract stream

Only the concatenation laws and the distinguished separator are needed
to split a proof into lines. Prefix comparison replaces any appeal to
the stream being a standard finite list.
-/

namespace SIT.Lines

structure Stream (W : Type) where
  cat : W → W → W
  empty : W
  sep : W
  assoc (a b c : W) : cat (cat a b) c = cat a (cat b c)
  leftId (a : W) : cat empty a = a
  rightId (a : W) : cat a empty = a
  leftCancel {a b c : W} : cat a b = cat a c → b = c
  rightCancel {a b c : W} : cat a c = cat b c → a = b
  unit {a b : W} : cat a b = empty → a = empty ∧ b = empty
  nonempty : sep ≠ empty
  prime {a b : W} : cat a b = sep → a = empty ∨ b = empty
  compare {a b c d : W} : cat a b = cat c d →
    (∃ u, c = cat a u ∧ b = cat u d) ∨ (∃ u, a = cat c u ∧ d = cat u b)

namespace Stream

variable {W : Type} (S : Stream W)

def breakAt (p : W) : Prop := p = S.empty ∨ ∃ r, p = S.cat r S.sep

def clean (a : W) : Prop := ¬ ∃ u v, a = S.cat (S.cat u S.sep) v

def segment (p r a : W) : Prop :=
  S.breakAt r ∧ S.clean a ∧ ∃ v, p = S.cat (S.cat (S.cat r a) S.sep) v

def member (p a : W) : Prop := ∃ r, S.segment p r a

def good (ok : W → W → Prop) (p : W) : Prop :=
  S.breakAt p ∧ ∀ r a, S.segment p r a → ok r a

variable {p q r a d : W} {ok : W → W → Prop}

theorem break_cat (hp : S.breakAt p) (hq : S.breakAt q) : S.breakAt (S.cat p q) := by
  rcases hq with rfl | ⟨v, rfl⟩
  · rw [S.rightId]; exact hp
  · exact Or.inr ⟨S.cat p v, (S.assoc _ _ _).symm⟩

/-- A suffix of a string ending at a line boundary ends at a line boundary. -/
theorem break_suffix (h : S.breakAt (S.cat p q)) : S.breakAt q := by
  rcases h with h | ⟨t, h⟩
  · exact Or.inl (S.unit h).2
  rcases S.compare h with ⟨u, _, hu⟩ | ⟨u, _, hu⟩
  · exact Or.inr ⟨u, hu⟩
  rcases S.prime hu.symm with rfl | hq
  · rw [S.leftId] at hu
    exact Or.inr ⟨S.empty, hu.symm.trans (S.leftId _).symm⟩
  · exact Or.inl hq

theorem clean_empty : S.clean S.empty := by
  rintro ⟨_, _, h⟩
  exact S.nonempty (S.unit (S.unit h.symm).1).2

theorem clean_cat (hp : S.clean p) (hq : S.clean q) : S.clean (S.cat p q) := by
  rintro ⟨u, v, h⟩
  rcases S.compare h with ⟨t, ht, hv⟩ | ⟨t, ht, _⟩
  · have hb := S.break_suffix (p := p) (q := t) (Or.inr ⟨u, ht.symm⟩)
    rcases hb with rfl | ⟨r, rfl⟩
    · rw [S.rightId] at ht
      exact hp ⟨u, S.empty, ht.symm.trans (S.rightId _).symm⟩
    · exact hq ⟨r, v, hv⟩
  · exact hp ⟨u, t, ht⟩

/-- In a single clean line, a nonempty prefix ending in a separator
    must already be the whole line. -/
theorem single_end {t u : W} (ha : S.clean a)
    (h : S.cat a S.sep = S.cat (S.cat t S.sep) u) :
    u = S.empty ∧ a = t := by
  have hu : S.breakAt u := S.break_suffix (p := S.cat t S.sep)
    (Or.inr ⟨a, h.symm⟩)
  rcases hu with rfl | ⟨v, rfl⟩
  · rw [S.rightId] at h
    exact ⟨rfl, S.rightCancel h⟩
  · rw [← S.assoc] at h
    exact False.elim (ha ⟨t, v, S.rightCancel h⟩)

theorem no_segment_empty : ¬ S.segment S.empty r a := by
  rintro ⟨_, _, v, h⟩
  exact S.nonempty (S.unit (S.unit h.symm).1).2

theorem segment_single (ha : S.clean a) (h : S.segment (S.cat a S.sep) r d) :
    r = S.empty ∧ d = a := by
  obtain ⟨hr, _, v, h⟩ := h
  rcases hr with rfl | ⟨t, rfl⟩
  · rw [S.leftId] at h
    exact ⟨rfl, (S.single_end ha h).2.symm⟩
  · rw [S.assoc (S.cat t S.sep) d, S.assoc (S.cat t S.sep)] at h
    have he := (S.single_end ha h).1
    exact False.elim (S.nonempty (S.unit (S.unit he).1).2)

theorem segment_left (h : S.segment p r a) : S.segment (S.cat p q) r a := by
  obtain ⟨hr, ha, v, rfl⟩ := h
  exact ⟨hr, ha, S.cat v q, S.assoc _ _ _⟩

theorem segment_right (hp : S.breakAt p) (h : S.segment q r a) :
    S.segment (S.cat p q) (S.cat p r) a := by
  obtain ⟨hr, ha, v, rfl⟩ := h
  refine ⟨S.break_cat hp hr, ha, v, ?_⟩
  repeat rw [S.assoc]

theorem member_left (h : S.member p a) : S.member (S.cat p q) a := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, S.segment_left hr⟩

theorem member_right (hp : S.breakAt p) (h : S.member q a) : S.member (S.cat p q) a := by
  obtain ⟨r, hr⟩ := h
  exact ⟨S.cat p r, S.segment_right hp hr⟩

/-- A complete line of the concatenation lies to one side of the
    boundary. In the right case the prefix includes the entire left part. -/
theorem segment_split (hp : S.breakAt p) (h : S.segment (S.cat p q) r a) :
    S.segment p r a ∨ ∃ t, r = S.cat p t ∧ S.segment q t a := by
  obtain ⟨hr, ha, v, h⟩ := h
  rw [S.assoc r a S.sep, S.assoc r (S.cat a S.sep)] at h
  rcases S.compare h with ⟨u, hru, hq⟩ | ⟨u, hpu, hu⟩
  · have hb : S.breakAt u := S.break_suffix (p := p) (hru ▸ hr)
    right
    refine ⟨u, hru, hb, ha, v, ?_⟩
    rw [hq]
    repeat rw [S.assoc]
  have hb : S.breakAt u := S.break_suffix (p := r) (hpu ▸ hp)
  rcases hb with rfl | ⟨k, rfl⟩
  · rw [S.rightId] at hpu
    rw [S.leftId] at hu
    right
    refine ⟨S.empty, ?_, Or.inl rfl, ha, v, ?_⟩
    · rw [S.rightId, hpu]
    · rw [S.leftId]; exact hu.symm
  left
  refine ⟨hr, ha, ?_⟩
  rcases S.compare hu with ⟨w, hw, _⟩ | ⟨w, hw, _⟩
  · refine ⟨w, ?_⟩
    rw [hpu, hw]
    repeat rw [S.assoc]
  · obtain ⟨_, rfl⟩ := S.single_end ha hw
    exact ⟨S.empty, by rw [S.rightId, hpu, S.assoc]⟩

theorem good_empty : S.good ok S.empty :=
  ⟨Or.inl rfl, fun _ _ h => False.elim (S.no_segment_empty h)⟩

theorem good_cat (mono : ∀ r a t, S.breakAt t → ok r a → ok (S.cat t r) a)
    (gp : S.good ok p) (gq : S.good ok q) : S.good ok (S.cat p q) := by
  refine ⟨S.break_cat gp.1 gq.1, ?_⟩
  intro r a h
  rcases S.segment_split gp.1 h with hl | ⟨t, rfl, ht⟩
  · exact gp.2 r a hl
  · exact mono t a p gp.1 (gq.2 t a ht)

theorem good_snoc (gp : S.good ok p) (ha : S.clean a) (step : ok p a) :
    S.good ok (S.cat (S.cat p a) S.sep) := by
  refine ⟨Or.inr ⟨_, rfl⟩, ?_⟩
  intro r d h
  rw [S.assoc] at h
  rcases S.segment_split gp.1 h with hl | ⟨t, hrt, ht⟩
  · exact gp.2 r d hl
  · obtain ⟨rfl, rfl⟩ := S.segment_single ha ht
    rw [S.rightId] at hrt
    exact hrt.symm ▸ step

theorem good_of_snoc (gpBreak : S.breakAt p)
    (h : S.good ok (S.cat (S.cat p a) S.sep)) : S.good ok p :=
  ⟨gpBreak, fun _ _ hr => h.2 _ _ (S.segment_left (S.segment_left hr))⟩

theorem member_snoc_iff (gpBreak : S.breakAt p) (ha : S.clean a) :
    S.member (S.cat (S.cat p a) S.sep) d ↔ S.member p d ∨ d = a := by
  constructor
  · rintro ⟨r, hr⟩
    rw [S.assoc] at hr
    rcases S.segment_split gpBreak hr with hl | ⟨t, _, ht⟩
    · exact Or.inl ⟨r, hl⟩
    · exact Or.inr (S.segment_single ha ht).2
  · rintro (h | rfl)
    · exact S.member_left (S.member_left h)
    · exact ⟨p, gpBreak, ha, S.empty, (S.rightId _).symm⟩

end Stream
end SIT.Lines
