import SIT.SharpWordIntervals

/-!
# Exact splitting of subformula occurrences

No complete subtree crosses a sibling boundary. Retaining the left
prefix in the proof of separation distinguishes equal siblings.
-/
namespace SIT.Sharp.Syntax
open Grammar Words
noncomputable section
variable {m : World} {T : Tallies} {L : Fm}
    {i : Node T m} {p a b x : m.R.Word} {t : Tok}

def Below (i : Node T m) (p a : m.R.Word) :=
  ∃ l r, a = l ⋄ i.val ⋄ r ∧ i.start = p ⋄ l

theorem Below.name (h : Below i p x) (hx : x.isName) : False := by
  obtain ⟨l,r,e,_⟩ := h
  exact no_head_in_name hx ⟨l,r,e⟩ i.form.1.2

theorem Below.split (ha : (T.weight m).Tree a) :
    Below i p (a ⋄ b) ↔ Below i p a ∨ Below i (p ⋄ a) b := by
  constructor
  · rintro ⟨l,r,e,eq⟩
    rcases m.stream.compare e with ⟨u,el,hu⟩|⟨u,he,hu⟩
    · exact .inr ⟨u,r,hu,by rw [eq,el,assoc]⟩
    change a = l ⋄ u at he
    change i.val ⋄ r = u ⋄ b at hu
    by_cases h0 : u = m.stream.empty
    · rw [h0,leftId] at hu
      rw [h0,rightId] at he
      exact .inr ⟨_,r,hu.symm.trans (leftId _).symm,by rw [rightId,he,eq]⟩
    left
    subst a
    rcases m.stream.compare hu with ⟨v,hv,_⟩|⟨v,ev,_⟩
    · exact ⟨l,v,by rw [hv],eq⟩
    have ueq : u = i.val := by
      apply Classical.byContradiction
      intro ne
      exact ha.suffix_drop h0 (i.form.1.1.before_le ⟨v,ev⟩ ne)
    exact ⟨l,m.stream.empty,by rw [rightId,ueq],eq⟩
  · rintro (⟨l,r,e,s⟩|⟨l,r,e,s⟩)
    · exact ⟨l,r ⋄ b,by rw [e,assoc,assoc],s⟩
    · exact ⟨a ⋄ l,r,by rw [e,assoc],by rw [s,assoc]⟩

theorem Below.disjoint (h : Below i p a) (k : Below i (p ⋄ a) b) : False := by
  obtain ⟨l,r,e,s⟩ := h
  obtain ⟨u,_,_,t⟩ := k
  rw [s,assoc] at t
  have q := m.stream.leftCancel t
  change l = a ⋄ u at q
  rw [e,assoc] at q
  have z := m.stream.leftCancel ((rightId _).trans q)
  exact i.form.1.1.ne (m.stream.unit (m.stream.unit z.symm).1).1

theorem Below.dropName (hx : x.isName) :
    Below i p (x ⋄ a) ↔ Below i (p ⋄ x) a :=
  (Below.split (T.name_tree hx)).trans (or_iff_right (fun h => h.name hx))

theorem part_tag (h : T.form m (m.R.word [t] ⋄ a)) :
    part i ⟨p,_,h⟩ ↔ i = ⟨p,_,h⟩ ∨ Below i (p ⋄ m.R.word [t]) a := by
  constructor
  · rintro ⟨l,r,e,s⟩
    change m.R.word [t] ⋄ a = l ⋄ i.val ⋄ r at e
    change i.start = p ⋄ l at s
    by_cases el : l = m.stream.empty
    · rw [el,leftId] at e
      rw [el,rightId] at s
      exact .inl (Node.ext s (i.form.1.1.unique h.1.1 ⟨r,e⟩))
    obtain ⟨u,rfl,hu⟩ := MatrixScan.token_left e.symm el
    exact .inr ⟨u,r,hu,by rw [s,assoc]⟩
  · rintro (rfl|⟨l,r,e,s⟩)
    · exact ⟨m.stream.empty,m.stream.empty,by rw [leftId,rightId],by rw [rightId]⟩
    · exact ⟨m.R.word [t] ⋄ l,r,by change m.R.word [t] ⋄ a = _; rw [e,assoc],
        by change i.start = p ⋄ _; rw [s,assoc]⟩

theorem unary_neg (L : Fm) (p : m.R.Word) (ha : T.form m a) :
    (intervals T L m).unary ⟨p,_,T.form_neg ha⟩ ⟨p ⋄ m.R.word [.neg],a,ha⟩ :=
  fun _ => part_tag _

theorem unary_all (L : Fm) (p : m.R.Word) (hx : x.isName) (ha : T.form m a) :
    (intervals T L m).unary ⟨p,_,T.form_all hx ha⟩ ⟨(p ⋄ m.R.word [.all]) ⋄ x,a,ha⟩ :=
  fun _ => (part_tag _).trans (or_congr Iff.rfl (Below.dropName hx))

theorem pair (L : Fm) (p : m.R.Word) (ha : T.form m a) (hb : T.form m b)
    (h : T.form m (m.R.word [t] ⋄ a ⋄ b)) :
    (intervals T L m).Pair ⟨p,_,h⟩ ⟨p ⋄ m.R.word [t],a,ha⟩ ⟨(p ⋄ m.R.word [t]) ⋄ a,b,hb⟩ :=
  ⟨fun _ => (part_tag _).trans (or_congr Iff.rfl (Below.split ha.1.1)),
    fun f g => Below.disjoint f g⟩

end
end SIT.Sharp.Syntax
