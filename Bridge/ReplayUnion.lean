import Bridge.ReplayFixed

/-! # Combining fixed and schematic axiom blocks without overlapping slots -/
namespace SIT.Sharp.Recast.Padded
open Sharp.Padded
variable [View]
open FragDef Words
variable {I : Type} {m : World} {p b : m.R.Word} {Γ : Ctx m.D}
    {W : List Nat} {d k : Nat} {u : Build.Data p d W}

theorem with_fixed (ls : List I) (R : I → Rows m)
    (read : ∀ i ∈ ls, RowReader m Γ p (R i))
    (fit : ∀ i ∈ ls, Fits p k (R i))
    (uniq : ∀ i ∈ ls, Unique p (R i))
    (give : ∀ i ∈ ls, ∀ {r a w}, m.stream.segment p r a → Chronological.Axiom a →
      R i r a w → Delivers b (fun _ => False) (u.lifted a) w)
    (cover : ∀ {r a}, m.stream.segment p r a → Chronological.Axiom a →
      (∃ A ∈ T0.axioms, a=m.R.word (word A)) ∨ ∃ i ∈ ls, ∃ w, R i r a w)
    (hw : 0 ∉ W) (depth : fixedDepth ≤ d) :
    ∃ U, RowReader m Γ p U ∧ AxKit b u (k + fixedRate W) U := by
  let as : List (Sum Fm I) := T0.axioms.map Sum.inl ++ ls.map Sum.inr
  let rows : Sum Fm I → Rows m := Sum.elim (basic m W) R
  have left {A : Fm} : Sum.inl A ∈ as ↔ A ∈ T0.axioms := by simp [as]
  have right {i : I} : Sum.inr i ∈ as ↔ i ∈ ls := by simp [as]
  refine select as rows ?_ ?_ ?_ ?_ ?_
  · rintro (A|i) h
    · exact basic_reader W A
    exact read _ (right.mp h)
  · rintro (A|i) h
    · exact fits_mono (Nat.le_add_left _ _) (basic_fits W (left.mp h))
    exact fits_mono (Nat.le_add_right _ _) (fit _ (right.mp h))
  · rintro (A|i) h
    · exact fun {_ _} _ {_ _} y z => y.2.trans z.2.symm
    exact uniq _ (right.mp h)
  · rintro (A|i) h
    · exact fun {_ _ _} seg _ entry => basic_gives hw (left.mp h) depth seg entry
    exact give _ (right.mp h)
  · intro r a seg ax
    rcases cover seg ax with ⟨A,hA,rfl⟩|⟨i,hi,w,hw⟩
    · exact ⟨_,left.mpr hA,_,rfl,rfl⟩
    exact ⟨_,right.mpr hi,w,hw⟩

end SIT.Sharp.Recast.Padded
