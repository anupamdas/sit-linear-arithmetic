import SIT.SharpMinimum

/-!
# The matrix scan applies to all sorted internal trees

The last token of an arity tree cannot be a tick. Starting at any
bounded quantifier, the first decrease supplies a complete subtree
inside the given word. Its sort check supplies the two full names.
-/
namespace SIT.Sharp.Grammar.Tallies
open Semantics.RingOps MatrixScan Words
variable {m : World} {T : Tallies} {x : m.R.Word}

theorem form.endsScan (hx : T.form m x) : Ends x := by
  rintro p rfl
  have ar : (T.weight m).Arity (m.R.word [.tick]) 1 :=
    T.arity .tick (by decide)
  have e : (T.weight m).neg (m.R.word [.tick]) = (T.weight m).pos (m.R.word [.tick]) :=
    m.R.add_cancel ar.score
  exact hx.1.1.suffix_drop ar.one.ne (e ▸ m.R.refl _)

theorem form.closedScan (hx : tallies.form m x) : Closed x := by
  rintro p r rfl
  have ne : m.R.word [.bd] ⋄ r ≠ m.stream.empty :=
    fun h => One.ne (a := m.R.word [.bd]) rfl (m.stream.unit h).1
  obtain ⟨t,⟨q,hq⟩,ht⟩ := Weight.first_tree (unitDrop m) (minimum m)
    (Weight.clean_parts hx.1.1.clean).2 (hx.1.1.suffix_drop ne)
  obtain ⟨s,he,hs⟩ := token_left hq.symm ht.ne
  have hti : Inside t (p ⋄ m.R.word [.bd] ⋄ r) := ⟨p,q,by rw [hq]⟩
  obtain ⟨d,_,y,h,ha⟩ := hx.2 _ hti ⟨ht,.bd,by decide,s,he⟩
  obtain ⟨hd,rfl⟩ := FragWord.Word.same_cut m.ind (he.symm.trans h) rfl
  cases (List.cons.inj (m.R.word_inj hd)).1
  obtain ⟨u,_,rfl,hu,v,w,rfl,hv,_⟩ := ha
  exact ⟨u,v,w ⋄ q,hu,hv,by rw [hs,assoc,assoc]⟩

end SIT.Sharp.Grammar.Tallies

namespace SIT.Sharp.Syntax
open Grammar MatrixScan Words
open FragPresentation (Clean)
noncomputable section
variable {m : World} {L : Fm} {a b x y g : m.R.Word}
private structure Safe (a : m.R.Word) : Prop where
  closed : Closed a
  ends : Ends a
  wf : WellBounds a
  fresh : Absent a

private theorem Safe.cat (ha : Safe a) (hb : Safe b) : Safe (a ⋄ b) :=
  ⟨ha.closed.cat hb.closed,ha.ends.cat hb.ends,
    (WellBounds.cat_iff ha.closed).mpr ⟨ha.wf,hb.wf⟩,
    (Absent.cat_iff ha.ends).mpr ⟨ha.fresh,hb.fresh⟩⟩

private theorem Safe.tag (d : Tok) (ha : Safe a) (hb : d ≠ .bd) (ht : d ≠ .tick) :
    Safe (m.R.word [d] ⋄ a) :=
  (Safe.mk (.token hb) (.token ht) (.token hb) (.token ht)).cat ha

private theorem Safe.active (h : GuardTests.Active x) : Safe x :=
  ⟨.name h.1,.name h.1,.name h.1,(Absent.name_iff h.1).mpr h.2.1⟩

private theorem Safe.var (i : Nat) (h : i ≠ 1) : Safe (m.R.word (varWord i)) := by
  have n := FragWord.Word.var_name m.ind m.R i
  exact ⟨.name n,.name n,.name n,(Absent.name_iff n).mpr (fun e => h (GuardTests.var_eq.mp e))⟩

private theorem Safe.printed (hw : L.WF) (hf : 1 ∉ L.vars) :
    Safe (m.R.word (word L)) :=
  ⟨(tallies.form_word (m := m) L).closedScan,(tallies.form_word (m := m) L).endsScan,
    (well_bounds_standard m L).mpr hw,(Reads.formula m L).absent.mpr hf⟩

private theorem safe_guard (hL : Clean L) (h : Guard L x g) : Safe g := by
  have x' := Safe.active h.1
  have u := Safe.var (m := m) 2 (by decide)
  have v := Safe.var (m := m) 3 (by decide)
  have w := Safe.var (m := m) 4 (by decide)
  have t := Safe.printed (m := m) hL.wf hL.avoids
  have s := Safe.printed (m := m) (FragPresentation.MSP.wf hL.wf) (FragPresentation.MSP.avoids hL.avoids)
  have size {a b : m.R.Word} (ha : Safe a) (hb : Safe b) :=
    Safe.tag .all (u.cat (Safe.tag .imp ((Safe.tag .eq (u.cat ha) (by decide) (by decide)).cat
      (Safe.tag .all (v.cat (Safe.tag .imp ((Safe.tag .eq (v.cat hb) (by decide) (by decide)).cat t)
        (by decide) (by decide))) (by decide) (by decide))) (by decide) (by decide))) (by decide) (by decide)
  rcases h.2 with h | ⟨a,_,ha,p⟩
  · rw [h]
    exact Safe.tag .zero x' (by decide) (by decide)
  have a' := Safe.active ha.1
  rcases p with (h|h|h|h|h) | ⟨b,_,hb,p⟩
  · rw [h]
    exact Safe.tag .eq (a'.cat x') (by decide) (by decide)
  · rw [h]
    exact Safe.tag .succ (a'.cat x') (by decide) (by decide)
  · rw [h]
    have p := Safe.tag .add ((x'.cat x').cat w) (by decide) (by decide)
    have q := Safe.tag .neg (Safe.tag .eq (w.cat a') (by decide) (by decide)) (by decide) (by decide)
    have r := Safe.tag .succ (w.cat a') (by decide) (by decide)
    have k := Safe.tag .imp (q.cat r) (by decide) (by decide)
    exact Safe.tag .all (w.cat (Safe.tag .imp (p.cat k) (by decide) (by decide))) (by decide) (by decide)
  · rw [h]
    exact size a' x'
  · rw [h]
    have k := Safe.tag .le (x'.cat w) (by decide) (by decide)
    exact Safe.tag .all (w.cat (Safe.tag .imp ((size a' w).cat k) (by decide) (by decide))) (by decide) (by decide)
  have b' := Safe.active hb.1
  rcases p with h | h | h
  · rw [h]
    exact Safe.tag .add ((a'.cat b').cat x') (by decide) (by decide)
  · rw [h]
    exact Safe.tag .mul ((a'.cat b').cat x') (by decide) (by decide)
  · rw [h]
    have pin {a b c : m.R.Word} (ha : Safe a) (hb : Safe b) (hc : Safe c) :=
      Safe.tag .all (ha.cat (Safe.tag .imp ((Safe.tag .eq (ha.cat hb) (by decide) (by decide)).cat hc)
        (by decide) (by decide))) (by decide) (by decide)
    exact pin v b' (pin u a' (pin w x' s))

theorem guard_valid (hL : Clean L) (h : Guard L x g) :
    x.isName ∧ Absent x ∧ WellBounds g ∧ Absent g := by
  have e := safe_guard hL h
  exact ⟨h.1.1,(Safe.active h.1).fresh,e.wf,e.fresh⟩

theorem guard_form (h : Guard L x g) : tallies.form m g := by
  have u := FragWord.Word.var_name m.ind m.R 2
  have v := FragWord.Word.var_name m.ind m.R 3
  have w := FragWord.Word.var_name m.ind m.R 4
  have tag {a b c : m.R.Word} (ha : a.isName) (hb : b.isName) (hc : tallies.form m c) :=
    tallies.form_all ha (tallies.form_imp (tallies.form_eq ha hb) hc)
  have size {a b : m.R.Word} (ha : a.isName) (hb : b.isName) :=
    tag u ha (tag v hb (tallies.form_word L))
  have hx := h.1.1
  rcases h.2 with h|⟨a,_,ha,k⟩
  · rw [h]; exact tallies.form_zero hx
  have ha := ha.1.1
  rcases k with (h|h|h|h|h)|⟨b,_,hb,k⟩
  · rw [h]; exact tallies.form_eq ha hx
  · rw [h]; exact tallies.form_succ ha hx
  · rw [h]
    have t := tallies.form_all w (tallies.form_imp (tallies.form_add hx hx w)
      (tallies.form_imp (tallies.form_neg (tallies.form_eq w ha)) (tallies.form_succ w ha)))
    rw [← assoc x x] at t
    exact t
  · rw [h]; exact size ha hx
  · rw [h]
    exact tallies.form_all w (tallies.form_imp (size ha w) (tallies.form_le hx w))
  have hb := hb.1.1
  rcases k with h|h|h
  · rw [h]
    have t := tallies.form_add ha hb hx
    rw [← assoc a b] at t
    exact t
  · rw [h]
    have t := tallies.form_mul ha hb hx
    rw [← assoc a b] at t
    exact t
  · rw [h]
    exact tag v hb (tag u ha (tag w hx (tallies.form_word (FragPresentation.MSP.matrix L))))

theorem matrix_neg (ha : tallies.form m a) :
    matrix tallies L m (m.R.word [.neg] ⋄ a) ↔ matrix tallies L m a := by
  rw [matrix,matrix,and_iff_right (tallies.form_neg ha),and_iff_right ha,pass_neg ha,
    WellBounds.tag (by decide),Absent.cat_iff (Ends.token (by decide)),
    and_iff_right (Absent.token (by decide))]

theorem matrix_imp (ha : tallies.form m a) (hb : tallies.form m b) :
    matrix tallies L m (m.R.word [.imp] ⋄ a ⋄ b) ↔ matrix tallies L m a ∧ matrix tallies L m b := by
  simp only [matrix,tallies.form_imp ha hb,ha,hb,pass_imp ha hb,
    WellBounds.tag (by decide : Tok.imp ≠ .bd),WellBounds.cat_iff ha.closedScan,
    Absent.cat_iff (Ends.token (by decide : Tok.imp ≠ .tick)),Absent.cat_iff ha.endsScan,
    Absent.token (by decide : Tok.imp ≠ .tick)]
  simp [and_assoc,and_comm,and_left_comm]

theorem matrix_equiv (ha : tallies.form m a) (hb : tallies.form m b) :
    matrix tallies L m (m.R.word [.iff] ⋄ a ⋄ b) ↔ matrix tallies L m a ∧ matrix tallies L m b := by
  simp only [matrix,tallies.form_iff_tag ha hb,ha,hb,pass_equiv ha hb,
    WellBounds.tag (by decide : Tok.iff ≠ .bd),WellBounds.cat_iff ha.closedScan,
    Absent.cat_iff (Ends.token (by decide : Tok.iff ≠ .tick)),Absent.cat_iff ha.endsScan,
    Absent.token (by decide : Tok.iff ≠ .tick)]
  simp [and_assoc,and_comm,and_left_comm]

theorem matrix_bd : ¬matrix tallies L m (m.R.word [.bd] ⋄ a) :=
  fun h => reject_bd h.1 h.2.2.2

theorem matrix_bind (cl : Clean L) (hx : x.isName) (hg : tallies.form m g) (ha : tallies.form m a) :
    matrix tallies L m (m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g ⋄ a) ↔
      Guard L x g ∧ matrix tallies L m a := by
  have h := tallies.form_all hx (tallies.form_imp hg ha)
  simp only [matrix,h,ha,pass_bind hx hg ha,
    WellBounds.tag (by decide : Tok.all ≠ .bd),WellBounds.cat_iff (Closed.name hx),WellBounds.name hx,
    WellBounds.tag (by decide : Tok.imp ≠ .bd),WellBounds.cat_iff hg.closedScan,
    Absent.cat_iff (Ends.token (by decide : Tok.all ≠ .tick)),Absent.token (by decide : Tok.all ≠ .tick),
    Absent.cat_iff (Ends.name hx),Absent.cat_iff (Ends.token (by decide : Tok.imp ≠ .tick)),
    Absent.token (by decide : Tok.imp ≠ .tick),Absent.cat_iff hg.endsScan,true_and]
  by_cases g' : Guard L x g
  · obtain ⟨_,a',b',c'⟩ := guard_valid cl g'
    simp [g',a',b',c']
  · simp [g']

theorem matrix_all (cl : Clean L) (hx : x.isName) :
    matrix tallies L m (m.R.word [.all] ⋄ x ⋄ a) ↔
      ∃ g d, a = m.R.word [.imp] ⋄ g ⋄ d ∧ Guard L x g ∧ matrix tallies L m d := by
  constructor
  · intro h
    have k := pass_good h.1 h.2.2.2
    have t : ∃ y g d, binder tallies L (m.R.word [.all] ⋄ x ⋄ a) y g d :=
      Classical.byContradiction fun n => k (.inr ⟨⟨_,rfl⟩,n⟩)
    obtain ⟨y,g,d,z⟩ := t
    obtain ⟨rfl,rfl⟩ := FragWord.Word.name_prefix m.ind hx z.2.1 (m.stream.leftCancel z.1)
    exact ⟨g,d,rfl,(matrix_bind cl hx z.2.2.1 z.2.2.2.2).mp h⟩
  · rintro ⟨g,d,rfl,t,k⟩
    exact (matrix_bind cl hx (guard_form t) k.1).mpr ⟨t,k⟩

end
end SIT.Sharp.Syntax
