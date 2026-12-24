import SIT.NameDescriptions
import SIT.OrdinaryLaws

/-!
# Verification of descriptions by the ordinary formula scan

The preceding binary description is recovered from the bounded table
and is a suffix of the current description. The resulting induction
works for nonstandard inputs, with both the trace and all arity scans
below a single parameter.
-/
namespace SIT.NameDescriptions
open Semantics.RingOps Scan NameTrace
open Param (Model)
open Scan.Grammar (counts)
open Words (varWord word)
variable {m : Model} {v x y : m.R.Word} {n : m.D} {W : List Nat}

theorem append_headers (W : List Nat) (h : counts.form m y) :
    counts.form m (m.R.word (headers W) ⋄ y) := by
  induction W with
  | nil =>
    change counts.form m ((m.R.stream m.ind).empty ⋄ y)
    rw [leftId]
    exact h
  | cons i is ih =>
    have e : m.R.word (headers (i::is)) =
        m.R.word [.all] ⋄ m.R.word (varWord i) ⋄ m.R.word (headers is) := by
      change m.R.word ([Words.Tok.all] ++ (varWord i ++ headers is)) = _
      rw [m.R.word_append m.ind,m.R.word_append m.ind]
    rw [e,assoc,assoc]
    exact counts.form_all (Word.var_name m.ind m.R i) ih

theorem append_part (W : List Nat) (b : Bool) (h : counts.form m y) :
    counts.form m (m.R.word (part W b) ⋄ y) := by
  have negAll : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
    m.R.word_append m.ind [.neg] [.all]
  have conj : m.R.word [.neg,.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.neg] ⋄ m.R.word [.imp] :=
    (m.R.word_append m.ind [.neg] [.neg,.imp]).trans
      (congrArg (join (m.R.word [.neg])) (m.R.word_append m.ind [.neg] [.imp]))
  have e (ts us : List Words.Tok) : m.R.word (ts ++ us) = m.R.word ts ⋄ m.R.word us :=
    m.R.word_append m.ind ts us
  simp only [part,e,negAll,conj,assoc]
  exact append_headers W (counts.form_neg (counts.form_all (Word.var_name m.ind m.R 2)
    (counts.form_neg (counts.form_neg (counts.form_imp (counts.form_word _)
      (counts.form_neg (counts.form_all (Word.var_name m.ind m.R 0)
        (counts.form_imp (counts.form_word _) h))))))))

theorem Describes.parent (h : Describes W n v x) (hv : v ≠ m.R.word [.v]) :
    ∃ b, ∃ t y : m.R.Word, m.R.LT t.scale v.scale ∧ Word.digitName b t v ∧
      Describes W n t y ∧ x = m.R.word (part W b) ⋄ y := by
  obtain ⟨u,⟨k,rfl,hu⟩,rfl⟩ := h
  have hk : k ≠ (m.R.stream m.ind).empty := by
    intro e
    exact hv (by rw [e,leftId])
  obtain ⟨b,t,ht,hb⟩ := half_exists hk
  obtain ⟨w,hw,rfl⟩ := hu.back hb ht
  refine ⟨b,t ⋄ m.R.word [.v],w ⋄ m.R.word (word (base W)),?_,?_,⟨w,⟨_,rfl,hw⟩,rfl⟩,?_⟩
  · exact (m.R.mul_lt _ _ _ (m.R.word [.v]).scale_ne).mpr hb.lt
  · have ek : m.R.ticks k = k := Word.ext rfl (Scan.Count.out hu).2.1.symm
    have et : m.R.ticks t = t := Word.ext rfl ht.symm
    have d := hb.digit
    unfold Semantics.RingOps.longVar at d
    rw [et,ek] at d
    exact d
  · exact assoc ..

private def Ready (W : List Nat) (m : Model) (n : m.D) (v : m.R.Word) :=
  ∀ x : m.R.Word, m.M.le x.scale n → Describes W n v x →
    m.M.le (cap x) n → counts.form m x

open UniformB in
private theorem ready_def (W : List Nat) : Weight.DropDef (Ready W) := by
  intro Γ n v c hn hv
  apply Pred.allWord c hn
  intro Δ ρ e x hx
  have d := c.lift e
  have g := hn.lift e
  refine (describes_def W d g (hv.lift e) hx).imp ?_
  exact ((hx.scanCapLe g d).imp (counts.form_def d g hx)).congr
    fun _ _ => ⟨fun f h => (f h).2,fun f h => ⟨h,f h⟩⟩

theorem Describes.form (h : Describes W n v x) : counts.form m x := by
  have aux (r : m.D) : ∀ t : m.R.Word, m.M.le t.scale r → Ready W m r t := by
    apply UniformB.wordInduction (P := Ready W) (ready_def W)
    intro t _ ih a _ ha hc
    by_cases ht : t = m.R.word [.v]
    · subst t
      rw [ha.zero]
      exact counts.form_word _
    obtain ⟨b,u,y,lt,_,hy,rfl⟩ := ha.parent ht
    have le := m.R.trans (cap_mono (Word.right_le_cat_scale m.ind _ _)) hc
    exact append_part W b (ih u lt y (m.R.trans (scale_le_cap _) le) hy le)
  let r := m.R.addFn (m.R.addFn n v.scale) (cap x)
  have hn : m.M.le n r := m.R.trans (m.R.le_add_right ..) (m.R.le_add_right ..)
  have hv : m.M.le v.scale r := m.R.trans (m.R.le_add_left ..) (m.R.le_add_right ..)
  have hc : m.M.le (cap x) r := m.R.le_add_left ..
  exact aux r v hv x (m.R.trans (scale_le_cap _) hc) (h.mono hn) hc

end SIT.NameDescriptions
