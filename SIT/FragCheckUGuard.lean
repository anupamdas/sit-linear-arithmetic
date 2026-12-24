import SIT.FragCheckUFold
import SIT.FragCheckGuardStandard
import SIT.FragUGuard

/-! # Uniform bounded tests for guarded rank and induction matrices -/

namespace SIT.FragU
open FragTable FragScan FragCheck FragPresentation
open Fold (parser W Values)
variable {Γ : Ctx} {a : WFn Γ} {v : VFn Γ}

private theorem tail_def (d : Words.Tok) (ha : WNum Γ a)
    {F : ∀ m, Γ.X m → W m → Prop}
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {u : WFn Δ},
      WNum Δ u → Pred Δ (fun m x => F m (r m x) (u m x))) :
    Pred Γ (fun m x => ∃ u, a m x = m.R.word [d] ⋄ u ∧ F m x u) := by
  refine (ha.cut (F := fun m x t u => t = m.R.word [d] ∧ F m x u)
    (fun {_ _} e {_ _} ht hu => (ht.eq (WNum.word _ [d])).and (hf e hu))).congr ?_
  intro m x
  exact ⟨fun ⟨_,u,h,rfl,p⟩ => ⟨u,h,p⟩,fun ⟨u,h,p⟩ => ⟨_,u,h,rfl,p⟩⟩

theorem WNum.starts (ha : WNum Γ a) :
    Pred Γ (fun m x => Guarded.starts (a m x)) :=
  (tail_def .all ha (F := fun _ _ u => u = u) (fun {_ _} _ {_} hu => hu.eq hu)).congr
    (fun _ _ => by simp [Guarded.starts])

theorem guarded_def (L : Fm) (i : Nat) {lower : Test} (hl : Defines lower)
    (ha : WNum Γ a) (hv : CanEval Γ v) (b : Bool) :
    Pred Γ (fun m x => Guarded.step L i (lower m) (a m x) b (v m x)) := by
  refine (ha.starts.neg.and (rule_def i hl ha hv b)).or ?_
  let Q (m : Model) (y : Γ.X m) (x g d : W m) := x.isName ∧ (parser m).form g ∧
    Guard L x g ∧ (parser m).form d ∧ v m y b d m.stream.empty
  refine (tail_def .all ha (F := fun m y u => ∃ x z, u = x ⋄ z ∧ ∃ s,
    z = m.R.word [.imp] ⋄ s ∧ ∃ g d, s = g ⋄ d ∧ Q m y x g d) ?_).congr ?_
  · intro Δ r e u hu
    apply hu.cut
    intro Θ s f x z hx hz
    apply tail_def .imp hz
    intro Υ t l w hw
    apply hw.cut
    intro Ξ q k g d hg hd
    have p := hx.lift (l.comp k)
    exact p.isName.and (hg.form.and ((p.guard L hg).and
      (hd.form.and (hv (e.comp (f.comp (l.comp k))) hd (WNum.empty _) b))))
  intro m y
  constructor
  · rintro ⟨_,h,x,_,rfl,_,rfl,g,d,rfl,z⟩
    exact ⟨x,g,d,h,z⟩
  · rintro ⟨x,g,d,h,z⟩
    exact ⟨_,h,x,_,rfl,_,rfl,g,d,rfl,z⟩

private theorem prior_def (m : Model) (L : Fm) (i : Nat) :
    FragDef.Delta m.h (Guarded.prior m L i) := by
  cases i with
  | zero =>
    intro Γ a ha
    exact (ha.eq ha).neg.congr (fun _ => by simp [Guarded.prior])
  | succ i => exact Guarded.holds_def m L i false

private noncomputable def engine (L : Fm) (i : Nat) : Engine :=
  fun m => Guarded.engine L i (lower := Guarded.prior m L i) (prior_def m L i)

private theorem root_eq (L : Fm) (i : Nat) (m : Model) (b : Bool) (w : W m) :
    Fold.root (engine L i m) b w = Guarded.holds m L i b w := by
  cases i <;> rfl

theorem WNum.guardedRank (ha : WNum Γ a) (L : Fm) (i : Nat) (b : Bool) :
    Pred Γ (fun m x => Guarded.holds m L i b (a m x)) := by
  induction i using Nat.strongRecOn generalizing Γ b with
  | ind i ih =>
    have lower : Defines (fun m => Guarded.prior m L i) := by
      intro Δ w hw
      cases i with
      | zero =>
        exact (hw.eq hw).neg.congr (fun _ _ => by simp [Guarded.prior])
      | succ i => exact ih i (Nat.lt_succ_self _) hw false
    have h : Operates (engine L i) := by
      intro Γ a v ha hv b
      exact guarded_def L i (lower := fun m => Guarded.prior m L i) lower ha hv b
    exact (h.root ha b).congr (fun m x => Iff.of_eq (root_eq L i m b (a m x)))

theorem WNum.guardedMatrix (ha : WNum Γ a) (L : Fm) (i : Nat) :
    Pred Γ (fun m x => Guarded.matrix m L i (a m x)) :=
  ha.form.and (ha.wellBounds.and (ha.absent.and (ha.guardedRank L i true)))

namespace GraphFold

private theorem prior_def (m : Model) (i : Nat) :
    FragDef.Delta m.h (Fold.prior (parser m) i) := by
  cases i with
  | zero =>
    intro Γ a ha
    exact (ha.eq ha).neg.congr (fun _ => by simp [Fold.prior])
  | succ i => exact Fold.holds_def (parser m) i false

private noncomputable def engine (i : Nat) : Engine :=
  fun m => Fold.engine (parser m) i (lower := Fold.prior (parser m) i) (prior_def m i)

private theorem root_eq (i : Nat) (m : Model) (b : Bool) (w : W m) :
    Fold.root (engine i m) b w = Fold.holds (parser m) i b w := by
  cases i <;> rfl

end GraphFold

theorem WNum.graphRank (ha : WNum Γ a) (i : Nat) (b : Bool) :
    Pred Γ (fun m x => Fold.holds (parser m) i b (a m x)) := by
  induction i using Nat.strongRecOn generalizing Γ b with
  | ind i ih =>
    have lower : Defines (fun m => Fold.prior (parser m) i) := by
      intro Δ w hw
      cases i with
      | zero =>
        exact (hw.eq hw).neg.congr (fun _ _ => by simp [Fold.prior])
      | succ i => exact ih i (Nat.lt_succ_self _) hw false
    have h : Operates (GraphFold.engine i) := by
      intro Γ a v ha hv b
      exact rule_def i (lower := fun m => Fold.prior (parser m) i) lower ha hv b
    exact (h.root ha b).congr (fun m x => Iff.of_eq (GraphFold.root_eq i m b (a m x)))

theorem WNum.graphMatrix (ha : WNum Γ a) (i : Nat) :
    Pred Γ (fun m x => Fold.matrix m i (a m x)) :=
  ha.form.and (ha.bounded.and (ha.absent.and (ha.graphRank i true)))

end SIT.FragU
