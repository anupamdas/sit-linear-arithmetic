import SIT.FragCalcNameBlocks
import SIT.FragGuardedConcrete
import SIT.FragCheckSig

/-!
# The unary-name library for the guarded checker

All name induction, including the construction of an actual proof word
for each requested certificate, is specialized to the structural checker.
No constructor closure, naming trace, or scan hypotheses are needed here.
-/
namespace SIT.FragCheck.GuardBridge
open FragBuss FragDef FragModal FragPresentation FragName.Templates Semantics

variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i) (hi : 1 ≤ i)
    {L : Fm} (hL : Clean L) (hl : Means R L)

def description (W : List Nat) (v x : H.ring.Word) : Prop :=
  Describes (pos hL.wf hi) (tests H hi hL hl) W v x

theorem description_def (W : List Nat) {Γ : Ctx D} {v x : WFn H Γ}
    (hv : WNum H Γ v) (hx : WNum H Γ x) :
    Both R Γ (fun j => description H hi hL hl W (v j) (x j)) := by
  by_cases he : ∃ σ u, Γ.sat σ u
  · obtain ⟨σ,u,hu⟩ := he
    exact describes_def hi W (closed H hi hL hl) (labels_def H hi hL hl Γ).sig hu hv hx
  constructor <;> exact ⟨.eq .zero .zero,rfl,fun σ u h => (he ⟨σ,u,h⟩).elim⟩

private def blank (D : Type) : Ctx D := ⟨Unit,0,fun _ _ => True,fun _ _ _ _ => trivial⟩

private theorem blank_sat (R : Ops D) : (blank D).sat (fun _ => R.zero) () := trivial

theorem description_total (W : List Nat) {v : H.ring.Word} (hv : v.isName) :
    ∃ x, description H hi hL hl W v x :=
  total hi W (closed H hi hL hl) (labels_def H hi hL hl (blank D)).sig (blank_sat R) hv

theorem description_unique {W : List Nat} {v x y : H.ring.Word}
    (a : description H hi hL hl W v x) (b : description H hi hL hl W v y) : x = y :=
  Describes.unique (H := H) hi (blank_sat R) a b

/-- One prefix and two cost exponents selected before the functional
    model. The resulting proofs use only the guarded Hilbert calculus. -/
theorem name_blocks :
    ∃ W : List Nat, 0 ∉ W ∧ ∃ C E : Nat,
      ∀ {D : Type} {R : Ops D} (H : R.Models i) (hl : Means R L),
        (∀ {v x : H.ring.Word} {z : Bool}, description H hi hL hl W v x →
          IsZero (m := model H hL hl) v z →
          Proof (pos hL.wf hi) (tests H hi hL hl) (power H.ring v.scale C)
            (line (m := model H hL hl) (pos hL.wf hi) z
              (wrap (m := model H hL hl) (pos hL.wf hi) W x))) ∧
        (∀ {v w x y : H.ring.Word}, description H hi hL hl W v x →
          description H hi hL hl W w y → v ≠ w →
          Proof (pos hL.wf hi) (tests H hi hL hl)
            (power H.ring (H.ring.mulFn v.scale w.scale) E)
            (apartLine (m := model H hL hl) (pos hL.wf hi)
              (wrap (m := model H hL hl) (pos hL.wf hi) W x)
              (wrap (m := model H hL hl) (pos hL.wf hi) W y))) := by
  obtain ⟨xs,h⟩ := blocks hi (pos hL.wf hi)
  let W := xs.filter (· != 0)
  have hW : 0 ∉ W := by simp [W]
  obtain ⟨C,E,c,s⟩ := h W hW (by intro j hj he; simp [W,hj,he])
  refine ⟨W,hW,C,E,?_⟩
  intro D R H hl
  have cl := closed H hi hL hl
  have lab := (labels_def H hi hL hl (blank D)).sig
  constructor
  · rintro v x z ⟨t,_,tr,hx⟩ hz
    exact c cl lab (blank_sat R) tr hx hz
  · rintro v w x y ⟨t,_,tr,hx⟩ ⟨r,_,ts,hy⟩ ne
    exact s cl lab (blank_sat R) tr ts hx hy ne

end SIT.FragCheck.GuardBridge
