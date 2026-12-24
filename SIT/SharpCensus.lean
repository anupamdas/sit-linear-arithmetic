import SIT.SharpCensusLaw
import SIT.SharpReports

/-! A bounded arithmetic interface to the unique value of a prefix count. -/
namespace SIT.Sharp.Census
open Uniform

theorem Test.read {F : Kind} (h : Test F) {Γ : Uniform.Ctx} {x n z : Uniform.Fn Γ}
    (hx : Num Γ x) (hn : Num Γ n) (hz : Num Γ z)
    (le : ∀ (m : World) y, m.O.le (n m y) (m.O.len (z m y))) {A : ∀ m, Γ.X m → m.D → Prop}
    (hA : ∀ {Δ : Uniform.Ctx} {r : Proj Δ Γ}, Uniform.Ext Δ Γ r → ∀ {v : Uniform.Fn Δ},
      Num Δ v → Uniform.Pred Δ (fun m y => A m (r m y) (v m y))) :
    Uniform.Pred Γ (fun m y => A m y (count (m:=m) F (x m y) (n m y))) := by
  let p := fun (m : World) y => m.O.succ (m.O.add (z m y) (z m y))
  have hp : Num Γ p := (hz.add hz).succ
  have g : Uniform.Pred Γ (fun m y => ∃ c, m.O.le c (n m y) ∧
      Reports m F (x m y) (n m y) (p m y) c ∧ A m y c) := by
    apply hn.bind
    intro Δ r e v hv
    exact (h.reports (hx.lift e) (hn.lift e) (hp.lift e) hv).and (hA e hv)
  apply g.congr
  intro m y
  have hs : m.O.le (n m y) (m.O.len (p m y)) := by
    unfold p
    rw [m.h.len_odd]
    exact m.h.discrete.trans (le m y) (le_add m.h _ _)
  have nz : m.O.len (p m y) ≠ m.O.zero :=
    mt (len_zero_iff m.h _).mp (m.h.discrete.succ_ne_zero _)
  constructor
  · rintro ⟨c,_,rep,ac⟩
    rwa [← (h.report_iff hs nz).mp rep]
  · intro a
    obtain ⟨_,_,law,value⟩ := h.law (x m y) (le m y)
    exact ⟨_,law.bound (m.h.discrete.refl _) value,(h.report_iff hs nz).mpr rfl,a⟩

end SIT.Sharp.Census
