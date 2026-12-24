import Bridge.ReplayRanges
import Bridge.BuildDef

/-! # A sharp script reader for the two blocks of each printed line -/
namespace SIT.Sharp.Recast.Padded
open Sharp.Padded
variable [View]
open FragDef Semantics
variable {m : World} {Γ Δ : Ctx m.D} {p : m.R.Word} {U V : Rows m}

def RowReader (m : World) (Γ : Ctx m.D) (p : m.R.Word) (U : Rows m) :=
  ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {s a : WFn m.h Δ},
    Counted m Δ s → Counted m Δ a → (∀ y, m.stream.segment p (s y) (a y)) →
    ∀ {F : Δ.X → m.R.Word → Prop}, Build.OnWords m Δ F →
      Pred m.O Δ (fun y => ∃ w, U (s y) (a y) w ∧ F y w)

omit [View] in
theorem RowReader.lift (h : RowReader m Γ p U) {r : Δ.X → Γ.X} (e : Ext Δ Γ r) :
    RowReader m Δ p U :=
  fun {_ _} g {_ _} => h (e.comp g)

omit [View] in
/-- Restrict the context of the row tests to actual input segments. -/
theorem eachPrinted (hp : Counted m Γ (fun _ => p))
    {P : Γ.X → m.R.Word → m.R.Word → Prop}
    (test : ∀ {Δ : Ctx m.D} {f : Δ.X → Γ.X}, Ext Δ Γ f → ∀ {s a : WFn m.h Δ},
      Counted m Δ s → Counted m Δ a → (∀ y, m.stream.segment p (s y) (a y)) →
        Pred m.O Δ (fun y => P (f y) (s y) (a y))) :
    Pred m.O Γ (fun y => ∃ s a, m.stream.segment p s a ∧ P y s a) := by
  have all : Pred m.O Γ (fun y => ∀ s a, m.stream.segment p s a →
      ¬(m.stream.segment p s a ∧ P y s a)) := by
    apply hp.eachSegment
    intro Δ f e s a hs ha
    let seg := fun y => m.stream.segment p (s y) (a y)
    let g := Δ.subExt seg
    apply Pred.neg
    exact ((hp.toWordDef.lift e).segment hs.toWordDef ha.toWordDef).guard
      (test (e.comp g) (hs.lift g) (ha.lift g) (fun y => y.property))
  refine all.neg.congr ?_
  intro y
  constructor
  · intro fail
    exact Classical.byContradiction fun no =>
      fail (fun s a seg h => no ⟨s,a,seg,h.2⟩)
  · rintro ⟨s,a,seg,h⟩ all
    exact all s a seg ⟨seg,h⟩

theorem tape_reader (k : Nat) (hp : Counted m Γ (fun _ => p))
    (hu : RowReader m Γ p U) (hv : RowReader m Γ p V) :
    Reader m Γ (tape p k U V) := by
  intro Δ r e F hf
  let P := fun y s a =>
    (∃ w, U s a w ∧ F y (offset (k+k) s) (middle k s a) w) ∨
    (∃ w, V s a w ∧ F y (middle k s a) (offset (k+k) (m.stream.push s a)) w)
  refine (eachPrinted (P := P) (hp.lift e) ?_).congr ?_
  · intro Θ g f s a hs ha seg
    let h := e.comp f
    have left := (Num.emb m.h Θ (k+k)).mul hs.size
    have width := (Num.emb m.h Θ k).mul ha.size.succ
    have mid := left.add width
    have right := (mid.add width).congr (fun y => (next_offset k (s y) (a y)).symm)
    apply Pred.or
    · apply hu h hs ha seg (F := fun y => F (g y) (offset (k+k) (s y)) (middle k (s y) (a y)))
      intro Ψ _ l u hword
      exact hf (f.comp l) (left.lift l) (mid.lift l) hword
    · apply hv h hs ha seg (F := fun y => F (g y) (middle k (s y) (a y))
        (offset (k+k) (m.stream.push (s y) (a y))))
      intro Ψ _ l u hword
      exact hf (f.comp l) (mid.lift l) (right.lift l) hword
  · intro y
    constructor
    · rintro ⟨s,a,seg,⟨w,h,g⟩|⟨w,h,g⟩⟩
      · exact ⟨_,_,w,⟨s,a,seg,Or.inl ⟨rfl,rfl,h⟩⟩,g⟩
      · exact ⟨_,_,w,⟨s,a,seg,Or.inr ⟨rfl,rfl,h⟩⟩,g⟩
    · rintro ⟨_,_,w,⟨s,a,seg,⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩⟩,g⟩
      · exact ⟨s,a,seg,Or.inl ⟨w,h,g⟩⟩
      · exact ⟨s,a,seg,Or.inr ⟨w,h,g⟩⟩

end SIT.Sharp.Recast.Padded
