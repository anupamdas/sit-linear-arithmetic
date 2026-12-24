import SIT.FragBalanceWeight
import SIT.FragWordName

/-!
# Balances of arbitrary unary names

A prefix induction proves that a word with zero payload has equal
positive and negative counts, even for a nonstandard number of ticks.
-/
namespace SIT.FragScan.Grammar.Tallies
open FragTable FragDef Semantics.RingOps
variable (T : Tallies) {m : Model} {x y : m.R.Word}

theorem zero_parts (h : (x ⋄ y).raw = m.R.emb 0) :
    x.raw = m.R.emb 0 ∧ y.raw = m.R.emb 0 := by
  have he : m.R.addFn x.raw (m.R.mulFn x.scale y.raw) = m.R.emb 0 := h
  obtain ⟨a,b⟩ := (m.R.add_eq_zero ..).mp he
  exact ⟨a,((m.R.mul_eq_zero ..).mp b).resolve_left x.scale_ne⟩

theorem ticks_level (hx : x.raw = m.R.emb 0) :
    (T.weight m).pos x = (T.weight m).neg x := by
  refine wordInduction x (P := fun w => w.raw = m.R.emb 0 →
    (T.weight m).pos w = (T.weight m).neg w) ?_ ?_ ?_ hx
  · intro Γ u hu
    exact ((hu.raw.eq (Num.emb m.h _ 0)).imp
      (T.observe hu (A := Eq) (fun a b => a.eq b))).yes
  · intro _
    rw [(T.weight m).pos_empty,(T.weight m).neg_empty]
  intro u d _ hd ih hw
  obtain ⟨hu,h0⟩ := zero_parts hw
  have ed : d = m.R.word [.tick] := Word.ext hd h0
  have hh : (T.weight m).neg d = (T.weight m).pos d := by
    rw [ed]
    exact m.R.add_cancel (T.arity .tick (by decide)).score
  obtain ⟨h1,h2⟩ := Weight.clean_parts (FragWord.clean_of_raw_zero m.R m.ind hw)
  rw [(T.weight m).pos_cat h1 h2,(T.weight m).neg_cat h1 h2,ih hu,hh]

theorem name_tree (h : x.isName) : (T.weight m).Tree x := by
  obtain ⟨q,rfl⟩ := (FragWord.Word.name_iff m.ind x).mp h
  let u := m.R.ticks q
  let v := m.R.word [.v]
  have e : u.raw = m.R.emb 0 := rfl
  have h1 := FragWord.clean_of_raw_zero m.R m.ind e
  have h2 : (T.weight m).Tree v := (T.arity .v (by decide)).leaf
  change (T.weight m).Tree (u ⋄ v)
  refine (Weight.tree_iff _ _).mpr ⟨m.stream.clean_cat h1 h2.clean,?_,?_⟩
  · rw [(T.weight m).pos_cat h1 h2.clean,(T.weight m).neg_cat h1 h2.clean,
      T.ticks_level e,h2.sum,m.R.add_assoc]
  · intro p hp ne
    have pre : Pref p u := by
      rcases Weight.pref_join hp ne with ⟨h,_⟩|⟨a,rfl,h,f⟩
      · exact h
      · rw [Weight.pref_one (r := v) rfl h f,rightId]
        exact Pref.refl _
    obtain ⟨a,ha⟩ := pre
    rw [ha] at e
    rw [T.ticks_level (zero_parts e).1]
    exact m.R.refl _

end SIT.FragScan.Grammar.Tallies
