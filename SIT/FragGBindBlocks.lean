import SIT.FragGBindReadBase
import SIT.FragCalcActive
import SIT.FragModalMatches

/-! # Fixed cost blocks for the constructor equations in a guard -/
namespace SIT.FragNode.GBind
open FragScan FragBuss FragPositive Names FragModal FragModal.Replay
open FragName.Templates (wrap headers)
open Equation (eq2)
noncomputable section
variable {i : Nat} {D : Type} {R : Ops D} {H : R.Models i} {hi : 1 ≤ i}
    {W : List Nat} {t q a : H.ring.Word} {u : Tree} {ρ : Nat → H.ring.Word}
    {z f : P → H.ring.Word} {E K : Nat}
local notation "μ" => words H hi
local notation "M" => bundle H hi

structure Apply (H : R.Models i) (hi : 1 ≤ i) (W : List Nat)
    (f z : P → H.ring.Word) (b : H.ring.Word) : Prop where
  form : ∀ j, (grammar H hi).form (f j)
  clean : ∀ j, (stream H hi).clean (f j)
  cost : ∀ j, R.le (f j).scale (power H.ring (Replay.weight (bundle H hi) b) (Pass.cost W + 1))
  eq : ∀ j, wrap (m := bundle H hi) (hp hi) W (f j) = z j

def Block (H : R.Models i) (hi : 1 ≤ i) (W : List Nat)
    (f : P → H.ring.Word) (q b : H.ring.Word) (E : Nat) (B : F) :=
  Available (hp hi) (table H hi) E q b
    (Model.print (m := bundle H hi) (hp hi) f (B.subst (pass W 0)))

theorem Block.raise {b : H.ring.Word} {B : F}
    (h : Block H hi W f q b E B) (e : E ≤ K) : Block H hi W f q b K B :=
  fun _ s g => (h _ s g).raise e

theorem select (rd : Read (m := μ) W t ρ a u z) :
    ∃ f, Apply H hi W f z ((μ).R.word [.all] ⋄ ρ 0 ⋄ ((μ).R.word [.imp] ⋄ u.eval ρ ⋄ a)) := by
  let f (j : P) := Classical.choose (rd.ready j).1
  have pr (j) : FragScan.Grammar.tallies.form (μ) (f j) ∧
      z j = wrap (m := M) (hp hi) W (f j) := Classical.choose_spec (rd.ready j).1
  refine ⟨f,fun j => (pr j).1,fun j => (pr j).1.1.1.clean,?_,fun j => (pr j).2.symm⟩
  intro j
  have le : R.le (f j).scale (z j).scale := by
    rw [(pr j).2]
    exact FragWord.Word.right_le_cat_scale (μ).ind.laws _ _
  have bound := H.ring.trans le (rd.ready j).2
  exact H.ring.trans bound (H.ring.trans (power_le_power (m := M) ((μ).R.word [.all] ⋄ ρ 0 ⋄ ((μ).R.word [.imp] ⋄ u.eval ρ ⋄ a)) (Nat.le_succ _))
    (power_mono (R := H.ring) (FragWord.Word.left_le_cat_scale (μ).ind.laws ((μ).R.word [.all] ⋄ ρ 0 ⋄ ((μ).R.word [.imp] ⋄ u.eval ρ ⋄ a)) (μ).stream.sep) _))

theorem print_cert {b : H.ring.Word} (h : Apply H hi W f z b) (j : P) (B : Fm) :
    Model.print (m := M) (hp hi) f ((NodeCert.cert B (Form.hole j)).subst (pass W 0)) =
    line (m := M) (hp hi) B (z j) := by
  have sub : (NodeCert.cert B (Form.hole j)).subst (pass W 0) =
      NodeCert.cert B ((fol P).atVar 0 (pass W 0 j 0)) := by
    simp only [NodeCert.cert,Form.ex,Form.conj,Form.eq,Form.subst,Form.subst_embed]
    rfl
  rw [sub,line_print,Equation.print_pass (hp hi)]
  exact congrArg (line (m := M) (hp hi) B) (h.eq j)

def Equates (hi : 1 ≤ i) (W : List Nat) (E : Nat) (s : Tree) :=
  ∀ {D : Type} {R : Ops D} {H : R.Models i} {t a q : H.ring.Word} {u : Tree}
    {ρ : Nat → H.ring.Word} {z f : P → H.ring.Word},
    Valid (m := words H hi) u ρ → Read (m := words H hi) W t ρ a u z →
    let b := (words H hi).R.word [.all] ⋄ ρ 0 ⋄ (words H hi).R.word [.imp] ⋄ u.eval ρ ⋄ a
    Apply H hi W f z b → s ∈ u.nodes →
    Block H hi W f q b E (equation isActive s)

theorem Equates.raise {s : Tree} (h : Equates hi W E s) (e : E ≤ K) : Equates hi W K s :=
  fun valid rd ap hs => (h valid rd ap hs).raise e

def composite : Tree → Prop
  | .one _ _ | .two _ _ _ | .three _ _ _ _ => True
  | _ => False

theorem composite_cost (hi : 1 ≤ i) (W : List Nat) (s : Tree) (hc : composite s) :
    ∃ E, Equates hi W E s := by
  cases s with
  | input | lit | fixed => contradiction
  | one d x =>
    by_cases h : (Grammar.slots d).length = 1
    · obtain ⟨E,r⟩ := Equation.available1 (hp hi) W d h (key (.one d x)) (key x) (Pass.cost W)
      refine ⟨E,?_⟩
      intro D R H t a q u ρ z f _ rd _ ap hs
      obtain ⟨_,e⟩ := rd.nodes _ hs
      rw [← ap.eq,← ap.eq] at e
      exact r (FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi))
        ap.form ap.clean ap.cost e
    · exact ⟨0,fun _ rd _ hs => (h (rd.nodes _ hs).1).elim⟩
  | two d x y =>
    by_cases h : (Grammar.slots d).length = 2
    · obtain ⟨E,r⟩ := Equation.available2 (hp hi) W d h (key (.two d x y)) (key x) (key y) (Pass.cost W)
      refine ⟨E,?_⟩
      intro D R H t a q u ρ z f _ rd _ ap hs
      obtain ⟨_,e⟩ := rd.nodes _ hs
      rw [← ap.eq,← ap.eq,← ap.eq] at e
      exact r (FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi))
        ap.form ap.clean ap.cost e
    · exact ⟨0,fun _ rd _ hs => (h (rd.nodes _ hs).1).elim⟩
  | three d x y w =>
    by_cases h : (Grammar.slots d).length = 3
    · obtain ⟨E,r⟩ := Equation.available3 (hp hi) W d h (key (.three d x y w))
        (key x) (key y) (key w) (Pass.cost W)
      refine ⟨E,?_⟩
      intro D R H t a q u ρ z f _ rd _ ap hs
      obtain ⟨_,e⟩ := rd.nodes _ hs
      rw [← ap.eq,← ap.eq,← ap.eq,← ap.eq] at e
      exact r (FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi))
        ap.form ap.clean ap.cost e
    · exact ⟨0,fun _ rd _ hs => (h (rd.nodes _ hs).1).elim⟩
end
end SIT.FragNode.GBind
