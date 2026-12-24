import SIT.SharpWordSplit
import SIT.SharpMatrixStandard

/-! # Constructor equations for the actual rank-zero test, on arbitrary words -/
namespace SIT.Sharp.Syntax
open Grammar Words
noncomputable section
variable {m : World} {T : Tallies} {L : Fm}
    {w a b p x y g d u v : m.R.Word} {t : Tok}

theorem different {e : Tok} (ne : e ≠ t) : ¬starts e (m.R.word [t] ⋄ a) := by
  rintro ⟨u,h⟩
  exact ne (List.cons.inj (m.R.word_inj (FragWord.Word.same_cut m.ind h.symm rfl).1)).1

theorem plain (f : T.form m (m.R.word [t] ⋄ a)) (bd : Tok.bd ≠ t) (all : Tok.all ≠ t) :
    (intervals T L m).plain ⟨p,_,f⟩ := by
  constructor
  · rintro (h|⟨h,_⟩)
    · exact different bd h
    · exact different all h
  · rintro _ ⟨_,_,h,_⟩
    exact different all ⟨_,h.1⟩

def Quiet (w : m.R.Word) :=
  ∀ t : Tok, t = .all ∨ t = .bd → ∀ p r, w ≠ p ⋄ m.R.word [t] ⋄ r

theorem Quiet.name (hx : x.isName) : Quiet x := by
  rintro t (rfl|rfl) p r h <;> rcases MatrixScan.token_in_name hx h with k|k <;> contradiction

theorem Quiet.tag (t : Tok) (h : t ≠ .all) (k : t ≠ .bd) : Quiet (m.R.word [t]) := by
  rintro _ (rfl|rfl) _ _ e
  · exact h (MatrixScan.token_in_token e)
  · exact k (MatrixScan.token_in_token e)

theorem Quiet.cat (ha : Quiet a) (hb : Quiet b) : Quiet (a ⋄ b) := by
  intro t ht p r h
  rcases MatrixScan.split_token h with ⟨q,g,_⟩|⟨q,_,g⟩
  · exact ha _ ht _ _ g
  · exact hb _ ht _ _ g

theorem Quiet.pass (h : Quiet a) : pass T L a := by
  rintro l w r e _ (⟨q,t⟩|⟨⟨q,t⟩,_⟩) <;> rw [t,assoc] at e
  · exact (h .bd (.inr rfl) _ _ e).elim
  · exact (h .all (.inl rfl) _ _ e).elim

theorem pass_atom (T : Tallies) (L : Fm) (m : World) (a : Atom) :
    pass T L (m.R.word (atomWord a)) := by
  apply Quiet.pass
  cases a <;> rw [atomWord,MatrixScan.cons_eq] <;> (try simp only [MatrixScan.append_eq]) <;>
    repeat' first | apply Quiet.cat | exact Quiet.tag _ (by decide) (by decide)
                  | exact Quiet.name (FragWord.Word.var_name m.ind m.R _)

theorem pass_neg (ha : T.form m a) :
    pass T L (m.R.word [.neg] ⋄ a) ↔ pass T L a := by
  rw [pass_iff L m.stream.empty (T.form_neg ha),
    Intervals.one (plain _ (by decide) (by decide)) (unary_neg L _ ha),← pass_iff]

theorem pass_pair (ha : T.form m a) (hb : T.form m b)
    (h : T.form m (m.R.word [t] ⋄ a ⋄ b)) (bd : Tok.bd ≠ t) (all : Tok.all ≠ t) :
    pass T L (m.R.word [t] ⋄ a ⋄ b) ↔ pass T L a ∧ pass T L b := by
  rw [pass_iff L m.stream.empty h,
    Intervals.two (plain _ bd all) (pair L _ ha hb h),← pass_iff,← pass_iff]

theorem pass_imp (ha : T.form m a) (hb : T.form m b) :
    pass T L (m.R.word [.imp] ⋄ a ⋄ b) ↔ pass T L a ∧ pass T L b :=
  pass_pair ha hb (T.form_imp ha hb) (by decide) (by decide)

theorem pass_equiv (ha : T.form m a) (hb : T.form m b) :
    pass T L (m.R.word [.iff] ⋄ a ⋄ b) ↔ pass T L a ∧ pass T L b :=
  pass_pair ha hb (T.form_iff_tag ha hb) (by decide) (by decide)

theorem pass_good (h : T.form m a) (p : pass T L a) : ¬bad T L a :=
  Intervals.root ((pass_iff L m.stream.empty h).mp p)

theorem reject_bd (h : T.form m (m.R.word [.bd] ⋄ a)) :
    ¬pass T L (m.R.word [.bd] ⋄ a) :=
  fun p => pass_good h p (.inl ⟨_,rfl⟩)

theorem pass_recognised (h : binder T L w x g d) : pass T L w ↔ pass T L d := by
  obtain ⟨rfl,hx,hg,sg,hd⟩ := h
  have f := T.form_imp hg hd
  have h := T.form_all hx f
  let p := m.stream.empty
  let q := (p ⋄ m.R.word [.all]) ⋄ x
  have k : (intervals T L m).skip ⟨p,_,h⟩ ⟨q ⋄ m.R.word [.imp],_,hg⟩ :=
    ⟨x,d,⟨rfl,hx,hg,sg,hd⟩,by simp only [header,q,assoc]⟩
  have ok : ¬(intervals T L m).bad ⟨p,_,h⟩ := by
    rintro (z|⟨_,z⟩)
    · exact different (by decide : Tok.bd ≠ .all) z
    · exact z ⟨x,g,d,rfl,hx,hg,sg,hd⟩
  rw [pass_iff L p h,Intervals.bind ok k (plain _ (by decide) (by decide))
    (unary_all L p hx f) (pair L q hg hd f),← pass_iff]

theorem pass_all (hx : x.isName) (ha : T.form m a) :
    pass T L (m.R.word [.all] ⋄ x ⋄ a) ↔
    ∃ g d, a = m.R.word [.imp] ⋄ g ⋄ d ∧ T.form m g ∧ Guard L x g ∧ T.form m d ∧ pass T L d := by
  constructor
  · intro p
    have ok := pass_good (T.form_all hx ha) p
    have b : ∃ y g d, binder T L (m.R.word [.all] ⋄ x ⋄ a) y g d :=
      Classical.byContradiction fun n => ok (.inr ⟨⟨_,rfl⟩,n⟩)
    obtain ⟨y,g,d,h⟩ := b
    obtain ⟨rfl,e⟩ := FragWord.Word.name_prefix m.ind hx h.2.1 (m.stream.leftCancel h.1)
    exact ⟨g,d,e,h.2.2.1,h.2.2.2.1,h.2.2.2.2,(pass_recognised h).mp p⟩
  · rintro ⟨g,d,rfl,hg,t,hd,p⟩
    exact (pass_recognised (x := x) (g := g) (d := d) ⟨rfl,hx,hg,t,hd⟩).mpr p

theorem pass_bind (hx : x.isName) (hg : T.form m g) (hd : T.form m d) :
    pass T L (m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g ⋄ d) ↔ Guard L x g ∧ pass T L d := by
  rw [pass_all hx (T.form_imp hg hd)]
  constructor
  · rintro ⟨u,v,e,hu,s,_,p⟩
    obtain ⟨rfl,rfl⟩ := hg.prefix hu (m.stream.leftCancel e)
    exact ⟨s,p⟩
  · exact fun h => ⟨g,d,rfl,hg,h.1,hd,h.2⟩

end
end SIT.Sharp.Syntax
