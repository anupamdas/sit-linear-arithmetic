import SIT.SharpGlobal

/-!
# Verification of a completed block count table

The table is a sharp relation on a fixed tape. Totality on the intended
range and the numerical bound are proved together by sharp induction.
Only the local extension property is required of the construction.
-/

namespace SIT.Sharp.Blocks
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {Γ : Ctx D} {σ : Val D} {x : Γ.X}
  {z J b : Fn Γ} {W : Γ.X → D → D → Prop} {P : D → Prop} {C : D → D → D → Prop}

theorem verify (H : R.Models 0) (hx : Γ.sat σ x)
    (hz : Num R Γ z) (hJ : Num R Γ J) (hb : Num R Γ b) (hw : RuleDef R Γ W)
    (lc : Local R P (b x) C)
    (Jbmax : R.le (R.mul (J x) (b x)) (R.len (z x)))
    (zero : W x R.zero R.zero)
    (unique : ∀ {j c d}, W x j c → W x j d → c = d)
    (step : ∀ j u, ¬ R.le (J x) j → W x j u → R.le u (R.mul j (b x)) →
      ∃ d, W x (R.succ j) d ∧ Next R (z x) (b x) C j u d) :
    Table R (z x) (J x) (b x) C (W x) := by
  let h := H.discrete
  let I : Γ.X → D → Prop := fun y j => R.le j (J y) →
    ∃ c, R.le c (R.len (z y)) ∧ W y j c ∧ R.le c (R.mul j (b y))
  have defI : Pred R Γ.push (fun y => I y.1 y.2) := by
    have hj := Num.last R Γ
    unfold I
    apply (hj.leS (hJ.lift Γ.ext)).imp
    apply (hz.lift Γ.ext).sharpEx
    intro Δ s e c hc
    exact (hw (Γ.ext.comp e) (hj.lift e) hc).and
      (hc.leS ((hj.lift e).mul (hb.lift (Γ.ext.comp e))))
  have start : I x R.zero := fun _ => ⟨_,h.least _,zero,h.least _⟩
  have advance' (j : D) (ih : I x j) : I x (R.succ j) := by
    intro le
    have lt : ¬ R.le (J x) j := fun bad => h.succ_gt _ (h.trans le bad)
    obtain ⟨u,_,wu,bu⟩ := ih ((h.total _ _).resolve_right lt)
    obtain ⟨d,wd,nd⟩ := step j u lt wu bu
    obtain ⟨a,_,ca,rfl⟩ := nd
    have len : R.le (R.add u a) (R.mul (R.succ j) (b x)) := by
      rw [succ_mul H]
      exact h.trans (add_r H bu _) (add_l H _ (lc.bound ca))
    exact ⟨_,h.trans len (h.trans (h.mul_mono _ le) Jbmax),wd,len⟩
  have all := Sharp.induct H (F := I) hx defI start advance'
  have bound {j c : D} (le : R.le j (J x)) (wu : W x j c) : R.le c (R.mul j (b x)) := by
    obtain ⟨e,_,we,hb⟩ := all j le
    rw [unique wu we]
    exact hb
  refine ⟨fun j le => (all j le).imp fun _ a => a.2.1,unique,zero,bound,?_⟩
  intro j c d lt wc wd
  obtain ⟨e,we,tr⟩ := step j c lt wc (bound ((h.total _ _).resolve_right lt) wc)
  rw [unique wd we]
  exact tr

end SIT.Sharp.Blocks
