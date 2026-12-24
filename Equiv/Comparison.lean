import Equiv.MSP
import Equiv.WeakSound
import Equiv.SeparateLength

/-! Exact strength of the printed length convention. Over the specified
functional Basic and sharp PIND, totality alone is the missing assertion.
We exhibit a single translated sentence witnessing the strictness. -/
namespace SIT.Presentation
open FragBuss Semantics Form FragLengthGraph FragPresentation Blocks

variable {D : Type} {R : Ops D} {M : Str D}

def totalLength : Fm := all 2 (ex 3 lengthF)

theorem sound_length (h : R.Basic) (j : PInduction R)
    (σ : Val D) (u : R.graphs.sat σ lengthF) : R.len (σ 2) = σ 3 :=
  Rank.Engine.spec_sound (m := ⟨D,R,h,j⟩) ((Geometric.spec_read h σ).mp u)

theorem means_iff_total (h : R.Basic) (j : PInduction R) :
    Means R lengthF ↔ R.graphs.Valid totalLength := by
  constructor
  · intro l σ x
    rw [Str.sat_ex]
    exact ⟨R.len x,(l _).mpr rfl⟩
  intro t σ
  refine ⟨sound_length h j σ,?_⟩
  intro f
  obtain ⟨y,e⟩ := (Str.sat_ex ..).mp (t σ (σ 2))
  have g : R.len (σ 2) = y := sound_length h j _ e
  have a : set (set σ 2 (σ 2)) 3 y = σ := by
    funext k
    by_cases h : k = 2 <;> by_cases i : k = 3 <;> simp [h,i,Semantics.set,g.symm.trans f]
  rwa [a] at e

theorem rel_implies_total [Nonempty D] (b : RelModels M) : M.Valid totalLength := by
  obtain ⟨R,rfl,h,g,j⟩ := Blocks.expansion.mp b
  exact (means_iff_total h j).mp g

theorem total_iff_rel (h : R.Basic) (j : PInduction R) :
    R.graphs.Valid totalLength ↔ RelModels R.graphs := by
  letI : Nonempty D := ⟨R.zero⟩
  exact ⟨fun g => (Blocks.models_iff h ((means_iff_total h j).mpr g)).mpr j,
    rel_implies_total⟩

theorem s_exact {a : Fm} (hw : a.WF) :
    Proves S a ↔ ∀ {D : Type} (R : Ops D), R.Basic → PInduction R →
      (∀ σ, R.sat σ (translate totalLength)) → ∀ σ, R.sat σ (translate a) := by
  rw [MSP.s_iff hw]
  simp only [translate_sat]
  exact ⟨fun p {_} R h j g => p R h j ((means_iff_total h j).mpr g),
    fun p {_} R h j g => p R h j ((means_iff_total h j).mp g)⟩

theorem strict_comparison :
    Proves S totalLength ∧
    ∃ (D : Type) (R : Ops D), R.Basic ∧ PInduction R ∧
      ∀ σ, ¬ R.sat σ (translate totalLength) := by
  refine ⟨Blocks.complete (show totalLength.WF from length_wf)
    (fun _ b => rel_implies_total b),?_⟩
  obtain ⟨X,R,h,j,x,g⟩ := counterexample
  refine ⟨X,R,h,j,?_⟩
  intro σ p
  obtain ⟨y,r⟩ := (Str.sat_ex ..).mp ((translate_sat R σ _).mp p x)
  exact g _ rfl r

end SIT.Presentation
