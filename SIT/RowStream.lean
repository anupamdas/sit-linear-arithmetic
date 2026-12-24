import SIT.Lines

/-!
# An auxiliary table on arbitrary streams

Each row is printed as a separator followed by a nonempty key and a
nonempty value, each with its own separator. The extra separator gives
an empty line at the beginning of each row, so that row boundaries
can be recognized without a parity counter or any syntax predicates.
No assumption that the input stream is a finite list is used here.
-/

namespace SIT.Lines.Stream

variable {W : Type} (S : Stream W)

def push (r a : W) := S.cat (S.cat r a) S.sep

def entry (a : W) := S.clean a ∧ a ≠ S.empty

def store (r a b : W) := S.push (S.push (S.push r S.empty) a) b

/-- A table occurrence, including the prefix strictly before it. -/
def row (t r a b : W) : Prop :=
  S.breakAt r ∧ S.entry a ∧ S.entry b ∧ S.segment t (S.push (S.push r S.empty) a) b

def lookup (t a b : W) : Prop := ∃ r, S.row t r a b

def uniqueKeys (t : W) : Prop :=
  ∀ r s a b c, S.row t r a b → S.row t s a c → r = s ∧ b = c

def checked (P : W → W → W → Prop) (t : W) : Prop :=
  S.breakAt t ∧ S.uniqueKeys t ∧ ∀ r a b, S.row t r a b → P r a b

variable {r s a b c d t p q : W}

theorem push_break (r a : W) : S.breakAt (S.push r a) := Or.inr ⟨_,rfl⟩

theorem push_seg (hr : S.breakAt r) (ha : S.clean a) : S.segment (S.push r a) r a :=
  ⟨hr,ha,S.empty,(S.rightId _).symm⟩

theorem push_seg_iff (hr : S.breakAt r) (ha : S.clean a) :
    S.segment (S.push r a) s b ↔ S.segment r s b ∨ s = r ∧ b = a := by
  constructor
  · intro h
    rw [push,S.assoc] at h
    rcases S.segment_split hr h with h | ⟨v,hv,ht⟩
    · exact Or.inl h
    · obtain ⟨rfl,rfl⟩ := S.segment_single ha ht
      rw [S.rightId] at hv
      exact Or.inr ⟨hv,rfl⟩
  · rintro (h|⟨rfl,rfl⟩)
    · exact S.segment_left (S.segment_left h)
    · exact S.push_seg hr ha

theorem push_inj (hr : S.breakAt r) (hs : S.breakAt s)
    (ha : S.clean a) (hb : S.clean b) (h : S.push r a = S.push s b) :
    r = s ∧ a = b := by
  have aux {r s a b : W} (hs : S.breakAt s) (ha : S.clean a)
      (h : ∃ v, s = S.cat r v ∧ a = S.cat v b) : r = s ∧ a = b := by
    obtain ⟨v,rfl,rfl⟩ := h
    rcases S.break_suffix hs with rfl | ⟨t,rfl⟩
    · rw [S.rightId,S.leftId]
      exact ⟨rfl,rfl⟩
    · exact (ha ⟨t,b,rfl⟩).elim
  rcases S.compare (S.rightCancel h) with h | h
  · exact aux hs ha h
  · exact ⟨(aux hr hb h).1.symm,(aux hr hb h).2.symm⟩

theorem segment_before (h : S.segment t (S.push r a) b)
    (hr : S.breakAt r) (ha : S.clean a) : S.segment t r a := by
  obtain ⟨_,_,v,rfl⟩ := h
  exact S.segment_left (S.segment_left (S.segment_left (S.push_seg hr ha)))

/-- Occurrences survive extension, with no change to their prefix. -/
theorem row_left (h : S.row p r a b) : S.row (S.cat p q) r a b :=
  ⟨h.1,h.2.1,h.2.2.1,S.segment_left h.2.2.2⟩

theorem row_push_iff (ht : S.breakAt t) (hc : S.clean c) :
    S.row (S.push t c) r a b ↔ S.row t r a b ∨
    S.breakAt r ∧ S.entry a ∧ S.entry b ∧ S.push (S.push r S.empty) a = t ∧ b = c := by
  rw [row,row,S.push_seg_iff ht hc]
  simp only [and_or_left]

/-- Appending a row creates exactly one new occurrence. The marker
prevents a key or value from being read across the old end. -/
theorem row_store_iff (ht : S.breakAt t) (hc : S.entry c) (hd : S.entry d) :
    S.row (S.store t c d) r a b ↔ S.row t r a b ∨ r = t ∧ a = c ∧ b = d := by
  unfold store
  rw [S.row_push_iff (S.push_break _ _) hd.1, S.row_push_iff (S.push_break _ _) hc.1,
    S.row_push_iff ht S.clean_empty]
  constructor
  · rintro (((h | ⟨_,_,hb,_,he⟩) | ⟨_,ha,_,he,_⟩) | ⟨hr,ha,_,he,hb⟩)
    · exact Or.inl h
    · exact (hb.2 he).elim
    · exact (ha.2 (S.push_inj (S.push_break _ _) ht ha.1 S.clean_empty he).2).elim
    · obtain ⟨he',he''⟩ := S.push_inj (S.push_break _ _) (S.push_break _ _) ha.1 hc.1 he
      exact Or.inr ⟨(S.push_inj hr ht S.clean_empty S.clean_empty he').1,he'',hb⟩
  · rintro (h | ⟨rfl,rfl,rfl⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr ⟨ht,hc,hd,rfl,rfl⟩

theorem lookup_store_iff (ht : S.breakAt t) (hc : S.entry c) (hd : S.entry d) :
    S.lookup (S.store t c d) a b ↔ S.lookup t a b ∨ a = c ∧ b = d := by
  constructor
  · rintro ⟨r,h⟩
    rcases (S.row_store_iff ht hc hd).mp h with h | ⟨_,he⟩
    · exact Or.inl ⟨r,h⟩
    · exact Or.inr he
  · rintro (⟨r,h⟩ | he)
    · exact ⟨r,(S.row_store_iff ht hc hd).mpr (Or.inl h)⟩
    · exact ⟨t,(S.row_store_iff ht hc hd).mpr (Or.inr ⟨rfl,he⟩)⟩

theorem no_row_empty : ¬ S.row S.empty r a b :=
  fun h => S.no_segment_empty h.2.2.2

theorem no_lookup_empty : ¬ S.lookup S.empty a b := by
  rintro ⟨_,h⟩
  exact S.no_row_empty h

theorem checked_empty {P : W → W → W → Prop} : S.checked P S.empty :=
  ⟨Or.inl rfl, fun _ _ _ _ _ h => (S.no_row_empty h).elim,
    fun _ _ _ h => (S.no_row_empty h).elim⟩

theorem checked_store {P : W → W → W → Prop}
    (ht : S.checked P t) (hc : S.entry c) (hd : S.entry d)
    (fresh : ∀ b, ¬ S.lookup t c b) (h : P t c d) :
    S.checked P (S.store t c d) := by
  refine ⟨S.push_break _ _,?_,?_⟩
  · intro r s a b e hr hs
    rw [S.row_store_iff ht.1 hc hd] at hr hs
    rcases hr with hr | ⟨rfl,rfl,rfl⟩
    · rcases hs with hs | ⟨rfl,rfl,rfl⟩
      · exact ht.2.1 _ _ _ _ _ hr hs
      · exact (fresh _ ⟨_,hr⟩).elim
    · rcases hs with hs | ⟨rfl,_,rfl⟩
      · exact (fresh _ ⟨_,hs⟩).elim
      · exact ⟨rfl,rfl⟩
  · intro r a b hr
    rcases (S.row_store_iff ht.1 hc hd).mp hr with hr | ⟨rfl,rfl,rfl⟩
    · exact ht.2.2 _ _ _ hr
    · exact h

end SIT.Lines.Stream
