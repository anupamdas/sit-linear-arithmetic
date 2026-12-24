import SIT.FragCalcNameTests
import SIT.FragNodeLayout
import SIT.FragNodeCert

/-!
# The variable entries read by the description layout

The graph includes the actual prefix printed in a parent. Its raw body
is recovered by one sharp cut. The row equations use the form test
alone, so the graph evaluated at level one agrees with
the same computation in every positive fragment.
-/
namespace SIT.FragNode.Names
open FragTable FragScan FragScan.Grammar FragBuss FragDef Words
open FragCheck.GuardBridge FragName.Templates
variable {W : List Nat} {m : Model} {v x y z t : m.R.Word}

def cost (W : List Nat) := (headers W).length + budget W

def graph (W : List Nat) (m : Model) (v z : m.R.Word) : Prop :=
  ∃ x, description m.h (Nat.le_refl _) FragU.cleanLength (FragU.meansLength m) W v x ∧
    z = m.R.word (headers W) ⋄ x

theorem graph_total (W : List Nat) (hv : v.isName) : ∃ z, graph W m v z := by
  obtain ⟨x,h⟩ := description_total m.h (Nat.le_refl _) FragU.cleanLength (FragU.meansLength m) W hv
  exact ⟨_,x,h,rfl⟩

theorem graph_unique (hx : graph W m v x) (hy : graph W m v y) : x = y := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  rw [description_unique m.h (Nat.le_refl _) FragU.cleanLength (FragU.meansLength m) ha hb]

theorem graph_out (h : graph W m v z) :
    v.isName ∧ tallies.form m z ∧ m.stream.clean z ∧ m.M.le z.scale (power m v.scale (cost W)) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨hv,ox,lx⟩ := FragName.Templates.Describes.out h
  have ok := ox.wrap (closed m.h (Nat.le_refl _) FragU.cleanLength (FragU.meansLength m)) W
  refine ⟨hv,ok.1,ok.2,?_⟩
  rw [cost,power,FragModal.power_add]
  exact m.R.mul_le_mul (FragModal.Model.lit_bound (m := model m.h FragU.cleanLength
    (FragU.meansLength m)) hv.scale_bound _) lx

theorem graph_standard {j : Nat} (h : graph W m (m.R.word (varWord j)) z) :
    z = m.R.word (word (ref W j)) := by
  obtain ⟨x,h,rfl⟩ := h
  exact FragName.Templates.Describes.literal h

theorem graph_ref (W : List Nat) (m : Model) (j : Nat) :
    graph W m (m.R.word (varWord j)) (m.R.word (word (ref W j))) := by
  obtain ⟨z,h⟩ := graph_total (m := m) W (FragWord.Word.var_name m.ind m.R j)
  exact graph_standard h ▸ h

theorem graph_def (W : List Nat) {Γ : Ctx m.D} {v z : WFn m.h Γ}
    (hv : WNum m.h Γ v) (hz : WNum m.h Γ z) :
    Both m.O Γ (fun x => graph W m (v x) (z x)) := by
  have p := hz.cut (Nat.le_refl _) (F := fun x a b => a = m.R.word (headers W) ∧
    description m.h (Nat.le_refl _) FragU.cleanLength (FragU.meansLength m) W (v x) b)
    (fun {Δ _} e {_ _} ha hb => (ha.eq (WNum.word m.h Δ (headers W))).and
      (description_def m.h (Nat.le_refl _) FragU.cleanLength (FragU.meansLength m) W
        (hv.lift e) hb))
  refine p.congr ?_
  intro x
  constructor
  · rintro ⟨_,b,e,rfl,h⟩
    exact ⟨b,h,e⟩
  · rintro ⟨b,h,e⟩
    exact ⟨_,b,e,rfl,h⟩

theorem input_iff : Layout.input (m := m) (graph W m) t false v z ↔ graph W m v z := Iff.rfl

variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {hi : 1 ≤ i}

theorem unwrapped {v z : H.ring.Word} (h : graph W (FragPositive.words H hi) v z) :
    ∃ x, description H hi FragU.cleanLength (FragPositive.length_meaning H hi) W v x ∧
       z = wrap (m := model H FragU.cleanLength (FragPositive.length_meaning H hi))
          (FragPresentation.pos FragU.cleanLength.wf hi) W x := by
  unfold graph at h
  obtain ⟨x,h,e⟩ := h
  refine ⟨x,?_,e⟩
  unfold description FragName.Templates.Describes Trace Row Follows at h ⊢
  simp only [nextBody_eq] at h ⊢
  exact h

end SIT.FragNode.Names
