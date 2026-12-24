import SIT.FragUTag
import SIT.FragUCount
import SIT.FragULines

/-!
# A single bounded grammar definition over all models

Three counts give the additive arity balance of the word and all its
prefixes. The sort tests quantify only over its actual factors, including
nonstandard factors. Every formula built by this file is independent of
the model and of the numerical bound on the input.
-/
namespace SIT.FragU
open FragTable (Model)
open FragScan FragScan.Grammar Words
variable {Γ : Ctx} {x : WFn Γ} {v : Fn Γ}

theorem WNum.tally (hx : WNum Γ x) (ts : List Tok) (hv : Num Γ v) :
    Pred Γ (fun m i => tallies.tally ts m (x m i) = v m i) := by
  apply Num.count hx.code hx.size hv
    (P := fun m i => m.h.letterAt (Nat.le_refl 1) (FragScan.Grammar.hasTag ts m) (x m i))
  intro Δ r e j hj
  exact (hx.lift e).letterAt hj (T := FragScan.Grammar.hasTag ts) (fun hu => hu.hasTag ts)

theorem WNum.readTally (hx : WNum Γ x) (ts : List Tok)
    {A : ∀ m : Model, Γ.X m → m.D → Prop}
    (ha : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num Δ v → Pred Δ (fun m i => A m (r m i) (v m i))) :
    Pred Γ (fun m i => A m i (tallies.tally ts m (x m i))) := by
  refine (hx.size.bind (F := fun m i a => tallies.tally ts m (x m i) = a ∧ A m i a) ?_).congr ?_
  · intro Δ r e v hv
    exact ((hx.lift e).tally ts hv).and (ha e hv)
  · intro m i
    constructor
    · rintro ⟨_,_,rfl,h⟩
      exact h
    · exact fun h => ⟨_,(tallies.valid m).wc_le (Nat.le_refl _) (FragScan.Grammar.hasTag ts m) _,rfl,h⟩

theorem WNum.observe (hx : WNum Γ x) {A : ∀ m : Model, m.D → m.D → Prop}
    (ha : ∀ {Δ : Ctx} {u v : Fn Δ}, Num Δ u → Num Δ v →
      Pred Δ (fun m i => A m (u m i) (v m i))) :
    Pred Γ (fun m i => A m ((tallies.weight m).pos (x m i)) ((tallies.weight m).neg (x m i))) := by
  apply hx.readTally atLeastTwo (A := fun m i a =>
    A m (m.R.addFn a (tallies.tally three m (x m i))) (tallies.tally leaf m (x m i)))
  intro Δ r e a a'
  apply (hx.lift e).readTally three (A := fun m i b =>
    A m (m.R.addFn (a m i) b) (tallies.tally leaf m (x m (r m i))))
  intro Θ s g b b'
  apply (hx.lift (e.comp g)).readTally leaf
    (A := fun m i c => A m (m.R.addFn (a m (s m i)) (b m i)) c)
  intro Ξ q j c c'
  exact ha (((a'.lift g).radd b').lift j) c'

theorem WNum.tree (hx : WNum Γ x) :
    Pred Γ (fun m i => (tallies.weight m).Tree (x m i)) := by
  refine Pred.congr ?_ (fun _ _ => (Weight.tree_iff _ _).symm)
  refine hx.clean.and ((hx.observe
    (A := fun m a b => b = m.R.addFn a (m.R.emb 1))
    (fun a b => b.eq (a.radd (Num.emb _ 1)))).and ?_)
  apply hx.allPref
  intro Δ r e p hp
  apply (hp.eq (hx.lift e)).neg.imp
  exact hp.observe (A := fun m a b => m.M.le b a) (fun a b => b.le a)

theorem WNum.candidate (hx : WNum Γ x) :
    Pred Γ (fun m i => tallies.candidate m (x m i)) :=
  hx.tree.and hx.formHead

theorem WNum.args (hx : WNum Γ x) (bs : List Bool) :
    Pred Γ (fun m i => Args (tallies.candidate m) bs (x m i)) := by
  induction bs generalizing Γ with
  | nil => exact hx.eq (WNum.empty Γ)
  | cons b bs ih =>
    simp only [Args]
    apply hx.cut
    intro Δ ρ e a u ha hu
    refine Pred.and ?_ (ih hu)
    cases b
    · exact ha.isName
    · exact ha.candidate

theorem WNum.shape (hx : WNum Γ x) :
    Pred Γ (fun m i => Shape (tallies.candidate m) (x m i)) := by
  unfold Shape
  apply Pred.anyTag
  intro d
  refine (hx.cut (F := fun m _ a u => a = m.R.word [d] ∧
    Args (tallies.candidate m) (slots d) u) ?_).congr ?_
  · intro Δ ρ e a u ha hu
    exact (ha.eq (WNum.word _ [d])).and (hu.args _)
  · intro m i
    constructor
    · rintro ⟨_,u,e,rfl,h⟩
      exact ⟨_,e,h⟩
    · rintro ⟨u,e,h⟩
      exact ⟨_,_,e,rfl,h⟩

theorem WNum.form (hx : WNum Γ x) :
    Pred Γ (fun m i => tallies.form m (x m i)) := by
  refine hx.candidate.and ?_
  apply hx.allInside
  intro Δ ρ e y hy
  exact hy.candidate.imp hy.shape

end SIT.FragU
