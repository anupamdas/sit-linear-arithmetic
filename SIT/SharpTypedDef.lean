import SIT.SharpTypedAnchor

/-!
# Bounded definitions of ordinary formula recognition across all worlds

The counter graph, prefix scan and factor scan suffice for this formula.
The grammar has no quantification over parse trees.
-/
namespace SIT.Sharp.Uniform
open Words
variable {Γ : Ctx} {x : WFn Γ}

theorem Pred.anyTag (ts : List Tok) {P : ∀ m, Γ.X m → Tok → Prop}
    (h : ∀ t, Pred Γ (fun m i => P m i t)) :
    Pred Γ (fun m i => ∃ t ∈ ts, P m i t) := by
  induction ts with
  | nil => exact ((Num.zero Γ).eq (Num.zero Γ)).neg.congr (by simp)
  | cons t ts ih => exact ((h t).or ih).congr (by simp)

theorem WNum.allInside (hx : WNum Γ x) {P : ∀ m, Γ.X m → m.R.Word → Prop}
    (h : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {y : WFn Δ}, WNum Δ y →
      Pred Δ (fun m i => P m (ρ m i) (y m i))) :
    Pred Γ (fun m i => ∀ y, Inside y (x m i) → P m i y) := by
  refine (hx.factor (F := fun m i a => ¬P m i a)
    (fun {_ _} e {_} hy => (h e hy).neg)).neg.congr ?_
  intro m i
  simp [Inside,FragCheck.Pattern.Occurs,join]

theorem WNum.formHead (hx : WNum Γ x) :
    Pred Γ (fun m i => Grammar.Head (x m i)) := by
  unfold Grammar.Head
  apply Pred.anyTag
  intro d
  refine (hx.cut (F := fun m _ a _ => a = m.R.word [d]) ?_).congr ?_
  · intro Δ ρ e a u ha _
    exact ha.eq (.word _ _)
  · intro m i
    exact ⟨fun ⟨_,u,e,h⟩ => ⟨u,h ▸ e⟩,fun ⟨u,e⟩ => ⟨_,u,e,rfl⟩⟩

end SIT.Sharp.Uniform

namespace SIT.Sharp.Grammar.Tallies
open Uniform
variable (T : Tallies) {Γ : Ctx} {x : WFn Γ}

theorem observe (hx : WNum Γ x) {A : ∀ m, Γ.X m → m.D → m.D → Prop}
    (h : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {u v : Fn Δ},
      Num Δ u → Num Δ v → Uniform.Pred Δ (fun m i => A m (ρ m i) (u m i) (v m i))) :
    Uniform.Pred Γ (fun m i => A m i ((T.weight m).pos (x m i)) ((T.weight m).neg (x m i))) := by
  apply T.read atLeastTwo hx (A := fun m i a =>
    A m i (m.R.addFn a (T.tally three m (x m i))) (T.tally leaf m (x m i)))
  intro Δ ρ e a ha
  apply T.read three (hx.lift e) (A := fun m i b =>
    A m (ρ m i) (m.R.addFn (a m i) b) (T.tally leaf m (x m (ρ m i))))
  intro Θ τ f b hb
  apply T.read leaf (hx.lift (e.comp f)) (A := fun m i c =>
    A m (ρ m (τ m i)) (m.R.addFn (a m (τ m i)) (b m i)) c)
  intro Ξ σ g c hc
  exact h (e.comp (f.comp g)) ((ha.lift (f.comp g)).radd (hb.lift g)) hc

theorem tree_def (hx : WNum Γ x) :
    Uniform.Pred Γ (fun m i => (T.weight m).Tree (x m i)) := by
  refine Uniform.Pred.congr (P := fun m i => m.stream.clean (x m i) ∧
    (T.weight m).neg (x m i) = m.R.addFn ((T.weight m).pos (x m i)) (m.R.emb 1) ∧
    ∀ p, Pref p (x m i) → p ≠ x m i → m.M.le ((T.weight m).neg p) ((T.weight m).pos p)) ?_
    (fun m i => (Weight.tree_iff _ _).symm)
  apply hx.clean.and
  apply Uniform.Pred.and
  · apply T.observe hx (A := fun m _ a b => b = m.R.addFn a (m.R.emb 1))
    exact fun {_ _} _ {_ _} ha hb => hb.eq (ha.radd (.emb _ _))
  · apply hx.allPref
    intro Δ ρ e y hy
    apply (hy.eq (hx.lift e)).neg.imp
    exact T.observe hy (A := fun m _ a b => m.M.le b a) (fun {_ _} _ {_ _} ha hb => hb.le ha)

theorem candidate_def (hx : WNum Γ x) :
    Uniform.Pred Γ (fun m i => T.candidate m (x m i)) :=
  (T.tree_def hx).and hx.formHead

theorem args_def (bs : List Bool) (hx : WNum Γ x) :
    Uniform.Pred Γ (fun m i => Args (T.candidate m) bs (x m i)) := by
  induction bs generalizing Γ with
  | nil => exact hx.eq (.empty Γ)
  | cons b bs ih =>
    simp only [Args]
    apply hx.cut
    intro Δ ρ e a u ha hu
    refine Uniform.Pred.and ?_ (ih hu)
    cases b
    · exact ha.isName
    · exact T.candidate_def ha

theorem shape_def (hx : WNum Γ x) :
    Uniform.Pred Γ (fun m i => Shape (T.candidate m) (x m i)) := by
  unfold Shape
  apply Uniform.Pred.anyTag
  intro d
  refine (hx.cut (F := fun m _ a u => a = m.R.word [d] ∧
    Args (T.candidate m) (slots d) u) ?_).congr ?_
  · intro Δ ρ e a u ha hu
    exact (ha.eq (.word _ _)).and (T.args_def _ hu)
  · intro m i
    constructor
    · rintro ⟨_,u,e,rfl,h⟩
      exact ⟨_,e,h⟩
    · rintro ⟨u,e,h⟩
      exact ⟨_,_,e,rfl,h⟩

theorem form_def (hx : WNum Γ x) :
    Uniform.Pred Γ (fun m i => T.form m (x m i)) := by
  refine (T.candidate_def hx).and ?_
  apply hx.allInside
  intro Δ ρ e y hy
  exact (T.candidate_def hy).imp (T.shape_def hy)

end SIT.Sharp.Grammar.Tallies
