import SIT.BalanceWeight
import SIT.ModelNames

/-!
# Arity balance of an arbitrary packed variable name

No standard index need have the given name. Bounded induction proves
that a word of ticks has equal positive and negative tallies. The
terminator then produces the first decrease.
-/

namespace SIT.Scan.Grammar.Tallies
open Param (Model)
open Semantics.RingOps UniformB

variable (T : Tallies) {m : Model} {x y : m.R.Word}

private def level (m : Model) (n : m.D) (x : m.R.Word) :=
  m.M.le (cap x) n → x.raw = m.R.emb 0 →
    trial m n x ∧ (T.weight m).pos x = (T.weight m).neg x

private theorem level_def : Weight.DropDef T.level := by
  intro Γ n x c hn hx
  exact (hx.scanCapLe hn c).imp ((hx.raw.eq c.zero).imp
    (T.observe (fun s u v w => s.R.mulFn u v = w)
      (fun _ hu hv hw => hu.mul hv hw) c hn hx))

theorem zero_parts (h : (x ⋄ y).raw = m.R.emb 0) :
    x.raw = m.R.emb 0 ∧ y.raw = m.R.emb 0 := by
  have he : m.R.addFn x.raw (m.R.mulFn x.scale y.raw) = m.R.emb 0 := h
  obtain ⟨a,b⟩ := (m.R.add_eq_zero ..).mp he
  exact ⟨a,((m.R.mul_eq_zero ..).mp b).resolve_left x.scale_ne⟩

theorem ticks_level (hx : x.raw = m.R.emb 0) :
    (T.weight m).pos x = (T.weight m).neg x := by
  refine (wordInduction (P := T.level) T.level_def m (cap x) ?_
    x (scale_le_cap x) (m.R.refl _) hx).2
  intro w _ ih hc hw
  have clean := m.R.clean_of_raw_zero m.ind hw
  refine ⟨⟨clean,hc⟩,?_⟩
  by_cases he : w = (m.R.stream m.ind).empty
  · rw [he,(T.weight m).pos_empty,(T.weight m).neg_empty]
  obtain ⟨u,d,rfl,hd⟩ := last he
  obtain ⟨hu,h0⟩ := zero_parts hw
  have low := ih u (shorter u hd)
    (m.R.trans (cap_mono (Word.left_le_cat_scale m.ind u d)) hc) hu
  have ed : d = m.R.word [.tick] := Word.ext hd h0
  have hh : (T.weight m).neg d = (T.weight m).pos d := by
    rw [ed]
    exact m.R.mul_cancel ((m.R.word [.v]).scale_ne)
      (T.arity .tick (by decide)).score
  obtain ⟨h1,h2⟩ := Weight.clean_parts clean
  rw [(T.weight m).pos_cat h1 h2,(T.weight m).neg_cat h1 h2,low.2,hh]

theorem name_tree (h : x.isName) : (T.weight m).Tree x := by
  obtain ⟨q,rfl⟩ := (Word.name_iff m.ind x).mp h
  let u := m.R.ticks q
  let v := m.R.word [.v]
  have e : u.raw = m.R.emb 0 := rfl
  have h1 := m.R.clean_of_raw_zero m.ind e
  have h2 : (T.weight m).Tree v := (T.arity .v (by decide)).leaf
  change (T.weight m).Tree (u ⋄ v)
  refine (Weight.tree_iff _ _).mpr ⟨(m.R.stream m.ind).clean_cat h1 h2.clean,?_,?_⟩
  · rw [(T.weight m).pos_cat h1 h2.clean,(T.weight m).neg_cat h1 h2.clean,
      T.ticks_level e,h2.sum,m.R.mul_assoc]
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

end SIT.Scan.Grammar.Tallies
