import SIT.BalanceLiterals
import SIT.ScanAdd

/-!
# Concrete arity scan

All three counters use the bounded pair transducer. Its full graph,
one-symbol count and concatenation law justify the arity scan and
the least-prefix decomposition for arbitrary model words.
-/

namespace SIT.Scan
open UniformB
open Param (Model Ctx Fun WFun)

noncomputable def counter (H : Test) (hH : TestDef H) : Counter H where
  get _ x := tally H hH x
  nil := by intro m; rw [tally_nil]; rfl
  cat := fun hx hy => tally_cat H hH hx hy
  one := fun hd hc => tally_one H hH hd hc
  bound := fun _ => tally_bound H hH _
  graph := fun hx hk hn c => hx.tally hk hn c hH

namespace Grammar

noncomputable def counts : Tallies :=
  ⟨counter _ (hasTag_def atLeastTwo),counter _ (hasTag_def three),counter _ (hasTag_def leaf)⟩

def Balanced (m : Model) := (counts.weight m).Tree

theorem balanced_def {Γ : Ctx} {n : Fun Γ} {x : WFun Γ}
    (c : Constants Γ) (hn : Num Γ n) (hx : WNum Γ x) :
    Pred Γ (fun s i => s.M.le (cap (x s i)) (n s i) ∧ Balanced s (x s i)) :=
  counts.tree_def c hn hx

variable {m : Model} {x y z u : m.R.Word}

theorem Balanced.unique (hx : Balanced m x) (hy : Balanced m y) (e : x ⋄ z = y ⋄ u) :
    x = y ∧ z = u := Weight.Forest.prefix hx hy e

theorem balanced_name (h : x.isName) : Balanced m x := counts.name_tree h

theorem balanced_literal (m : Model) (a : Fm) : Balanced m (m.R.word (Words.word a)) :=
  counts.word_tree m a

theorem balanced_binary (t : Words.Tok) (ht : t ≠ .sep) (ha : Balance.arity t = 2) :
    Balanced m (m.R.word [t] ⋄ x) ↔ ∃ a b, x = a ⋄ b ∧ Balanced m a ∧ Balanced m b := by
  have h := counts.arity (m := m) t ht
  rw [ha] at h
  exact h.binary_iff (counts.unitDrop m) (counts.minimum m)

theorem balanced_ternary (t : Words.Tok) (ht : t ≠ .sep) (ha : Balance.arity t = 3) :
    Balanced m (m.R.word [t] ⋄ x) ↔ ∃ a b c, x = a ⋄ b ⋄ c ∧
      Balanced m a ∧ Balanced m b ∧ Balanced m c := by
  have h := counts.arity (m := m) t ht
  rw [ha] at h
  exact h.ternary_iff (counts.unitDrop m) (counts.minimum m)

end Grammar
end SIT.Scan
