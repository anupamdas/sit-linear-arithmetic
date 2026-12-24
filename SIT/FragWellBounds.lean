import SIT.FragMatrixDef

/-!
# Detecting malformed ordinary variable bounds

The test forbids a bound-variable name immediately repeated after a
bounded quantifier token. Ordinary unbounded universal tokens remain
available for the separate check of guards.
-/
namespace SIT.FragMatrixScan
open FragTable (Model)
open FragScan Words FragDef
variable {m : Model} {x y u v : m.R.Word}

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

theorem well_bounds_standard (m : Model) (A : Fm) :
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

private theorem double_name {Γ : Ctx m.D} {x : WFn m.h Γ} (hx : WNum m.h Γ x) :
    Both m.O Γ (fun i => ∃ u r, u.isName ∧ x i = u ⋄ u ⋄ r) := by
  refine (hx.cut (Nat.le_refl 1) (F := fun _ u s => ∃ v t, s = v ⋄ t ∧
    (u.isName ∧ u = v)) ?_).congr ?_
  · intro Δ ρ e u s hu hs
    apply hs.cut (Nat.le_refl 1)
    intro Θ σ f v t hv _
    exact ((hu.lift f).isName).and ((hu.lift f).eq hv)
  intro i
  constructor
  · rintro ⟨u,_,he,_,r,rfl,hu,rfl⟩
    exact ⟨u,r,hu,he⟩
  · rintro ⟨u,r,hu,he⟩
    exact ⟨u,_,he,u,r,rfl,hu,rfl⟩

theorem well_bounds_def (m : Model) : Delta m.h (WellBounds (m := m)) := by
  intro Γ w hw
  refine (hw.tagCut [.bd] (P := fun _ _ s => ∃ u r, u.isName ∧ s = u ⋄ u ⋄ r)
    (by intro Δ ρ e p r _ hr; exact double_name hr)).neg.congr ?_
  intro i
  apply not_congr
  constructor
  · rintro ⟨p,_,he,u,r,hu,rfl⟩
    exact ⟨p,u,r,hu,he⟩
  · rintro ⟨p,u,r,hu,he⟩
    exact ⟨p,_,he,u,r,hu,rfl⟩

end SIT.FragMatrixScan
