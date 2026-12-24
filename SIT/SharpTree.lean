import SIT.SharpBalance
import SIT.Balance

/-! # Constructing the arity balance and reading unary names at rank zero -/
namespace SIT.Sharp.Grammar
open Words
noncomputable section
variable {m : World}
def atLeastTwo : List Tok := [.eq,.succ,.add,.mul,.le,.imp,.iff,.all,.bd]
def three : List Tok := [.add,.mul,.bd]
def leaf : List Tok := [.v]

namespace Tallies
variable (T : Tallies)

def weight (m : World) : Weight m where
  pos x := m.R.addFn (T.tally atLeastTwo m x) (T.tally three m x)
  neg x := T.tally leaf m x
  pos_empty := by rw [T.nil _ m,T.nil _ m,m.R.zero_add]
  neg_empty := T.nil _ m
  pos_cat := by
    intro x y _ _
    rw [T.cat,T.cat,m.R.add_assoc,
      ← m.R.add_assoc (T.tally atLeastTwo m y),m.R.add_comm (T.tally atLeastTwo m y),
      m.R.add_assoc,m.R.add_assoc]
  neg_cat := fun _ _ => T.cat ..

theorem arity (t : Tok) (ht : t ≠ .sep) :
    (T.weight m).Arity (m.R.word [t]) (Balance.arity t) := by
  have hc := FragWord.token_clean m.R m.ind ht
  have ho : One (m.R.word [t]) := rfl
  refine ⟨ho,hc,?_⟩
  simp only [weight,T.one,m.R.add_emb]
  apply congrArg m.R.emb
  cases t <;> simp [three,leaf,atLeastTwo,Balance.arity] at ht ⊢


theorem ticks_level {x : m.R.Word} (hx : x.raw = m.R.emb 0) :
    (T.weight m).pos x = (T.weight m).neg x := by
  have e (ts : List Tok) (h : .tick ∉ ts) := T.ticks ts h hx
  simp only [weight,e atLeastTwo (by decide),e three (by decide),e leaf (by decide),m.R.zero_add]

end Tallies
end
end SIT.Sharp.Grammar

namespace SIT.Sharp.Grammar.Tallies
open Semantics.RingOps
variable (T : Tallies) {m : World} {x y : m.R.Word}

theorem zero_parts (h : (x ⋄ y).raw = m.R.emb 0) :
    x.raw = m.R.emb 0 ∧ y.raw = m.R.emb 0 := by
  have he : m.R.addFn x.raw (m.R.mulFn x.scale y.raw) = m.R.emb 0 := h
  obtain ⟨a,b⟩ := (m.R.add_eq_zero ..).mp he
  exact ⟨a,((m.R.mul_eq_zero ..).mp b).resolve_left x.scale_ne⟩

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

end SIT.Sharp.Grammar.Tallies
