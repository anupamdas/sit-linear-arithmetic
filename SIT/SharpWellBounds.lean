import SIT.SharpMatrixStandard

/-!
# Detecting malformed ordinary variable bounds

The test forbids a bound-variable name immediately repeated after a
bounded quantifier token. Ordinary unbounded universal tokens remain
available for the separate check of guards.
-/
namespace SIT.Sharp.MatrixScan
open Words
variable {m : World} {x y u v : m.R.Word}

def WellBounds (x : m.R.Word) :=
  ¬∃ p u r, u.isName ∧ x = p ⋄ m.R.word [.bd] ⋄ u ⋄ u ⋄ r

theorem WellBounds.token {d : Tok} (h : d ≠ .bd) : WellBounds (m.R.word [d]) := by
  rintro ⟨_,_,_,_,e⟩
  exact h (token_in_token e)

theorem WellBounds.name (h : x.isName) : WellBounds x := (Bounded.name h).2

theorem WellBounds.left (h : WellBounds (x ⋄ y)) : WellBounds x := by
  rintro ⟨p,u,r,hu,rfl⟩
  exact h ⟨p,u,r ⋄ y,hu,by simp only [assoc]⟩

theorem WellBounds.right (h : WellBounds (x ⋄ y)) : WellBounds y := by
  rintro ⟨p,u,r,hu,rfl⟩
  exact h ⟨x ⋄ p,u,r,hu,by rw [assoc]⟩

private theorem same_pair {w : m.R.Word} (hu : u.isName) (hv : v.isName)
    (hw : w.isName) (e : u ⋄ u ⋄ x = v ⋄ w ⋄ y) : v = w := by
  obtain ⟨rfl,h⟩ := FragWord.Word.name_prefix m.ind hu hv e
  exact (FragWord.Word.name_prefix m.ind hu hw h).1

theorem WellBounds.cat_iff (hx : Closed x) :
    WellBounds (x ⋄ y) ↔ WellBounds x ∧ WellBounds y := by
  refine ⟨fun h => ⟨h.left,h.right⟩,?_⟩
  rintro ⟨ha,hb⟩ ⟨p,u,r,hu,he⟩
  rcases split_token he with ⟨q,hq,eq⟩ | ⟨q,_,hq⟩
  · obtain ⟨v,w,t,hv,hw,rfl⟩ := hx _ _ hq
    rw [assoc,assoc] at eq
    obtain rfl := same_pair hu hv hw eq
    exact ha ⟨p,v,t,hv,hq⟩
  · exact hb ⟨q,u,r,hu,hq⟩

theorem WellBounds.tag {d : Tok} (h : d ≠ .bd) :
    WellBounds (m.R.word [d] ⋄ x) ↔ WellBounds x :=
  (WellBounds.cat_iff (Closed.token h)).trans (and_iff_right (WellBounds.token h))

theorem WellBounds.bd_iff (hu : u.isName) (hv : v.isName) :
    WellBounds (m.R.word [.bd] ⋄ u ⋄ v ⋄ x) ↔ u ≠ v ∧ WellBounds x := by
  constructor
  · intro h
    refine ⟨?_,h.right.right.right⟩
    rintro rfl
    exact h ⟨_,u,x,hu,(leftId _).symm⟩
  · rintro ⟨hn,hx⟩
    have hy : WellBounds (u ⋄ v ⋄ x) :=
      (WellBounds.cat_iff (Closed.name hu)).mpr ⟨WellBounds.name hu,
        (WellBounds.cat_iff (Closed.name hv)).mpr ⟨WellBounds.name hv,hx⟩⟩
    rintro ⟨_,w,r,hw,he⟩
    rcases split_head he with ⟨_,h⟩ | ⟨q,hq⟩
    · exact hn (same_pair hw hu hv h.symm)
    · exact hy ⟨q,w,r,hw,hq⟩

theorem well_bounds_standard (m : World) (A : Fm) :
    WellBounds (m.R.word (word A)) ↔ A.WF := by
  induction A with
  | atom a =>
    exact iff_of_true (((Reads.atom m a).bounded.mpr rfl).2) trivial
  | hole i => cases i
  | imp a b ia ib | iff a b ia ib =>
    rw [word,Form.WF,cons_eq,WellBounds.tag (by decide),append_eq,
      WellBounds.cat_iff (Reads.formula m a).closed,ia,ib]
  | neg a ia =>
    rw [word,Form.WF,cons_eq,WellBounds.tag (by decide),ia]
  | all x a ia =>
    have hx := FragWord.Word.var_name m.ind m.R x
    rw [word,Form.WF,cons_eq,WellBounds.tag (by decide),append_eq,
      WellBounds.cat_iff (Closed.name hx),and_iff_right (WellBounds.name hx),ia]
  | bd x y a ia =>
    have hx := FragWord.Word.var_name m.ind m.R x
    have hy := FragWord.Word.var_name m.ind m.R y
    rw [word,Form.WF,cons_eq,append_eq,append_eq,assoc,WellBounds.bd_iff hx hy,ia]
    simp [Ne,var_eq]

end SIT.Sharp.MatrixScan

namespace SIT.Sharp.Uniform
open MatrixScan Words
variable {Γ : Ctx} {x : WFn Γ}

theorem WNum.tagCut (hx : WNum Γ x) (ts : List Tok)
    {P : ∀ m, Γ.X m → m.R.Word → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {u v : WFn Δ}, WNum Δ u → WNum Δ v →
        Pred Δ (fun m i => P m (ρ m i) (u m i) (v m i))) :
    Pred Γ (fun m i => ∃ p r, x m i = p ⋄ m.R.word ts ⋄ r ∧ P m i p r) := by
  refine (hx.subword (G := fun m i p w r => w = m.R.word ts ∧ P m i p r)
    (fun {_ _} e {_ _ _} hu hw hv => (hw.eq (.word _ _)).and (hp e hu hv))).congr ?_
  intro m i
  constructor
  · rintro ⟨p,_,r,he,rfl,h⟩
    exact ⟨p,r,he.trans (assoc ..),h⟩
  · rintro ⟨p,r,he,h⟩
    exact ⟨p,_,r,he.trans (assoc ..).symm,rfl,h⟩

theorem WNum.ends (hx : WNum Γ x) :
    Pred Γ (fun m i => Ends (x m i)) := by
  refine (hx.cut (F := fun m _ _ v => v = m.R.word [.tick])
    (by intro Δ ρ e u v _ hv; exact hv.eq (.word _ _))).neg.congr ?_
  intro m i
  constructor
  · exact fun h p he => h ⟨p,_,he,rfl⟩
  · rintro h ⟨p,_,he,rfl⟩
    exact h p he

theorem WNum.absent (hx : WNum Γ x) :
    Pred Γ (fun m i => Absent (x m i)) := by
  refine (hx.tagCut (varWord 1) (P := fun _ _ p _ => Ends p)
    (by intro Δ ρ e u v hu _; exact hu.ends)).neg.congr ?_
  intro m i
  exact not_congr (exists_congr fun _ => exists_congr fun _ => and_comm)

theorem WNum.wellBounds (hx : WNum Γ x) :
    Pred Γ (fun m i => WellBounds (x m i)) := by
  refine (hx.tagCut [.bd] (P := fun _ _ _ s => ∃ u z, s = u ⋄ z ∧
    u.isName ∧ ∃ v r, z = v ⋄ r ∧ u = v) ?_).neg.congr ?_
  · intro Δ ρ e p s _ hs
    apply hs.cut
    intro Θ σ f u z hu hz
    apply hu.isName.and
    apply hz.cut
    intro Ξ τ g v r hv _
    exact (hu.lift g).eq hv
  intro m i
  apply not_congr
  constructor
  · rintro ⟨p,_,he,u,_,rfl,hu,_,r,rfl,rfl⟩
    exact ⟨p,u,r,hu,he⟩
  · rintro ⟨p,u,r,hu,he⟩
    exact ⟨p,_,he,u,_,rfl,hu,u,r,rfl,rfl⟩

end SIT.Sharp.Uniform
