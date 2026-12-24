import SIT.TypedTree
import SIT.UniformTree

/-!
# Uniform bounded recognition of typed arity trees

At every cut the candidate subword and all its arguments fit the
original scale bound. We verify that the guarded tests for the arity
tree and the local argument checks agree with the full tests throughout
that domain. This yields a single formula for all models.
-/

namespace SIT.UniformB
open Scan Words
open Param (Model Ctx Fun WFun Proj Ext)
variable {Γ : Ctx} {x : WFun Γ}

/-- A disjunction over a fixed finite token list. -/
theorem Pred.anyTag (c : Constants Γ) (ts : List Tok)
    {P : ∀ m, Γ.X m → Tok → Prop}
    (h : ∀ t, Pred Γ (fun m i => P m i t)) :
    Pred Γ (fun m i => ∃ t ∈ ts, P m i t) := by
  induction ts with
  | nil => exact (c.zero.eq c.zero).neg.congr (by simp)
  | cons t ts ih => exact ((h t).or ih).congr (by simp)

theorem WNum.allInside (hx : WNum Γ x) (c : Constants Γ)
    {P : ∀ m, Γ.X m → m.R.Word → Prop}
    (h : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {y : WFun Δ}, WNum Δ y →
      Pred Δ (fun m i => P m (ρ m i) (y m i))) :
    Pred Γ (fun m i => ∀ y, Inside y (x m i) → P m i y) := by
  refine (hx.allCut c (P := fun m i _ r => ∀ y q, r = y ⋄ q → P m i y) ?_).congr ?_
  · intro Δ ρ e p r _ hr
    apply hr.allCut (c.lift e)
    intro Θ τ f y q hy _
    exact h (e.comp f) hy
  · intro m i
    constructor
    · rintro f y ⟨p,q,he⟩
      exact f _ _ he _ _ rfl
    · rintro f p _ e y q rfl
      exact f _ ⟨p,q,e⟩

theorem WNum.formHead (hx : WNum Γ x) (c : Constants Γ) :
    Pred Γ (fun m i => Grammar.Head (x m i)) := by
  unfold Grammar.Head
  apply Pred.anyTag c
  intro d
  refine (hx.cut c (P := fun m _ a _ => a = m.R.word [d]) ?_).congr ?_
  · intro Δ ρ e a u ha _
    exact ha.literal (c.lift e) _
  · intro m i
    exact ⟨fun ⟨_,u,e,h⟩ => ⟨u,h ▸ e⟩,fun ⟨u,e⟩ => ⟨_,u,e,rfl⟩⟩

end SIT.UniformB

namespace SIT.Scan.Grammar.Tallies
open UniformB
open Param (Model Ctx WFun Fun)
variable (T : Tallies) {m : Model} {x : m.R.Word} {n : m.D}

def checked (m : Model) (n : m.D) (x : m.R.Word) :=
  m.M.le (Scan.cap x) n ∧ T.candidate m x

theorem checked_def : Weight.DropDef T.checked := by
  intro Γ n x c hn hx
  exact ((T.tree_def c hn hx).and (hx.formHead c)).congr (fun _ _ => and_assoc)

theorem args_iff (bs : List Bool) (h : m.M.le (Scan.cap x) n) :
    Args (T.checked m n) bs x ↔ Args (T.candidate m) bs x := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    rw [Args,Args]
    apply exists_congr
    intro a
    apply exists_congr
    intro u
    apply and_congr_right
    rintro rfl
    have la := m.R.trans (cap_mono (Inside.left a u).le) h
    have lu := m.R.trans (cap_mono (Inside.right a u).le) h
    apply and_congr _ (ih lu)
    cases b
    · exact Iff.rfl
    · exact and_iff_right la

theorem shape_iff (h : m.M.le (Scan.cap x) n) :
    Shape (T.checked m n) x ↔ Shape (T.candidate m) x := by
  apply exists_congr
  intro d
  apply and_congr Iff.rfl
  apply exists_congr
  intro u
  apply and_congr_right
  rintro rfl
  exact T.args_iff _ (m.R.trans (cap_mono (Inside.right _ _).le) h)

theorem args_def (bs : List Bool) :
    Weight.DropDef (fun m n x => Args (T.checked m n) bs x) := by
  induction bs with
  | nil =>
    intro Γ n x c hn hx
    exact hx.eq c.empty
  | cons b bs ih =>
    intro Γ n x c hn hx
    simp only [Args]
    apply hx.cut c
    intro Δ ρ e a u ha hu
    have k := c.lift e
    refine Pred.and ?_ (ih k (hn.lift e) hu)
    cases b
    · exact ha.isName k
    · exact T.checked_def k (hn.lift e) ha

theorem shape_def : Weight.DropDef (fun m n x => Shape (T.checked m n) x) := by
  intro Γ n x c hn hx
  unfold Shape
  apply Pred.anyTag c
  intro d
  refine (hx.cut c (P := fun m i a u => a = m.R.word [d] ∧
    Args (T.checked m (n m i)) (slots d) u) ?_).congr ?_
  · intro Δ ρ e a u ha hu
    exact (ha.literal (c.lift e) _).and (T.args_def _ (c.lift e) (hn.lift e) hu)
  · intro m i
    constructor
    · rintro ⟨_,u,e,rfl,h⟩
      exact ⟨_,e,h⟩
    · rintro ⟨u,e,h⟩
      exact ⟨_,_,e,rfl,h⟩

theorem capped_iff :
    (T.checked m n x ∧ ∀ y, Inside y x → T.checked m n y → Shape (T.checked m n) y) ↔
      m.M.le (Scan.cap x) n ∧ T.form m x := by
  constructor
  · rintro ⟨⟨h,g⟩,f⟩
    refine ⟨h,g,?_⟩
    intro y e hy
    have le := m.R.trans (cap_mono e.le) h
    exact (T.shape_iff le).mp (f y e ⟨le,hy⟩)
  · rintro ⟨h,g,f⟩
    refine ⟨⟨h,g⟩,?_⟩
    intro y e hy
    exact (T.shape_iff hy.1).mpr (f y e hy.2)

theorem form_def : TreeTest T.form := by
  intro Γ n x c hn hx
  refine Pred.congr ?_ (fun _ _ => T.capped_iff)
  refine (T.checked_def c hn hx).and ?_
  apply hx.allInside c
  intro Δ ρ e y hy
  exact (T.checked_def (c.lift e) (hn.lift e) hy).imp
    (T.shape_def (c.lift e) (hn.lift e) hy)

end SIT.Scan.Grammar.Tallies
