import SIT.Lines

/-!
# A Hilbert proof check on streams

An axiom may start a proof. Modus ponens and generalization refer to
complete lines of the preceding prefix. No assumption on the number
of lines is needed to concatenate two such proofs.
-/

namespace SIT.Lines

structure Labels (W : Type) where
  form : W → Prop
  ax : W → Prop
  name : W → Prop
  impTag : W
  allTag : W

namespace Stream

variable {W : Type} (S : Stream W) (L : Labels W) {p q u a : W}

def ok (r a : W) : Prop :=
  L.form a ∧ (L.ax a ∨
    (∃ u, S.member r u ∧ S.member r (S.cat L.impTag (S.cat u a))) ∨
    (∃ v u, L.name v ∧ S.member r u ∧ a = S.cat L.allTag (S.cat v u)))

def accept (p a : W) : Prop :=
  S.good (S.ok L) p ∧ S.clean a ∧
    ∃ r, S.breakAt r ∧ p = S.cat (S.cat r a) S.sep

theorem ok_mono (r a t : W) (ht : S.breakAt t) (h : S.ok L r a) :
    S.ok L (S.cat t r) a := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ha | ⟨u, hu, hi⟩ | ⟨v, u, hv, hu, he⟩
  · exact Or.inl ha
  · exact Or.inr (Or.inl ⟨u, S.member_right ht hu, S.member_right ht hi⟩)
  · exact Or.inr (Or.inr ⟨v, u, hv, S.member_right ht hu, he⟩)

theorem accept_member (h : S.accept L p a) : S.member p a := by
  obtain ⟨_, ha, r, hr, rfl⟩ := h
  exact ⟨r, hr, ha, S.empty, (S.rightId _).symm⟩

theorem accept_snoc (hp : S.good (S.ok L) p) (ha : S.clean a) (hs : S.ok L p a) :
    S.accept L (S.cat (S.cat p a) S.sep) a :=
  ⟨S.good_snoc hp ha hs, ha, p, hp.1, rfl⟩

theorem accept_ax (hf : L.form a) (ha : S.clean a) (hx : L.ax a) :
    S.accept L (S.cat a S.sep) a := by
  have h := S.accept_snoc L S.good_empty ha ⟨hf, Or.inl hx⟩
  rw [S.leftId] at h
  exact h

theorem accept_gen {v : W} (hp : S.accept L p u) (hv : L.name v)
    (hf : L.form a) (ha : S.clean a) (he : a = S.cat L.allTag (S.cat v u)) :
    S.accept L (S.cat (S.cat p a) S.sep) a :=
  S.accept_snoc L hp.1 ha
    ⟨hf, Or.inr (Or.inr ⟨v, u, hv, S.accept_member L hp, he⟩)⟩

/-- The major proof goes first, the minor proof follows, and the final
    line is the conclusion of modus ponens. -/
theorem accept_mp (hp : S.accept L p (S.cat L.impTag (S.cat u a)))
    (hq : S.accept L q u) (hf : L.form a) (ha : S.clean a) :
    S.accept L (S.cat (S.cat (S.cat p q) a) S.sep) a := by
  have both := S.good_cat (S.ok_mono L) hp.1 hq.1
  exact S.accept_snoc L both ha ⟨hf, Or.inr (Or.inl
    ⟨u, S.member_right hp.1.1 (S.accept_member L hq), S.member_left (S.accept_member L hp)⟩)⟩

end Stream
end SIT.Lines
