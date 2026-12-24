import Bridge.BindValues
import Bridge.BindFirst
import Bridge.AxiomRows

/-! # The literal matrix-proof row for a guarded universal -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open Grammar Words FragLengthGraph Build FragDef
noncomputable section
variable {m : World} {p B w v : m.R.Word} {d : Nat} {W : List Nat}
    {u : Data p d W} {L : Library W}

def Rows (L : Library W) (u : Data p d W) (B w : m.R.Word) :=
  Mark.marked lengthF p d B ∧ ∃ t ρ a, First B t ρ a ∧
    ∃ f, Values u t ρ a f ∧ w = Syntax.block f (L.guardRows t)

theorem exist (L : Library W) (u : Data p d W) (h : Mark.marked lengthF p d B)
    (b : (Syntax.exam m).matrix B)
    (all : ∃ x a, B = m.R.word [.all] ⋄ x ⋄ a ∧ x.isName ∧ tallies.form m a) :
    ∃ w, Rows L u B w := by
  obtain ⟨t,ρ,a,g⟩ := First.exists (matches_exists b all)
  obtain ⟨f,hf⟩ := values_exists u (First.matches g) (First.mem g) h
  exact ⟨_,h,t,ρ,a,g,f,hf,rfl⟩

theorem Rows.enabled (h : Rows L u B w) : Mark.marked lengthF p d B ∧
    (Syntax.exam m).matrix B ∧
    ∃ x a, B = m.R.word [.all] ⋄ x ⋄ a ∧ x.isName ∧ tallies.form m a := by
  obtain ⟨mark,t,ρ,a,g,_⟩ := h
  have f := First.matches g
  have b := f.binder (First.mem g)
  refine ⟨mark,?_,_,_,b.1,b.2.1,tallies.form_imp b.2.2.1 b.2.2.2.2⟩
  rw [b.1]
  exact (Syntax.matrix_bind FragU.cleanLength b.2.1 b.2.2.1 b.2.2.2.2).mpr
    ⟨b.2.2.2.1,f.2.2.1⟩

theorem Rows.single (h : Rows L u B w) (h' : Rows L u B v) : w=v := by
  obtain ⟨_,t,ρ,a,g,f,hf,rfl⟩ := h
  obtain ⟨_,_,_,_,k,z,hz,rfl⟩ := h'
  obtain ⟨rfl,rfl,rfl⟩ := First.unique g k
  rw [hf.unique hz]

def amount (L : Library W) (t : Tree) := FragModal.Model.cost (L.guardRows t) * (Axiom.rate W + 1)

def rate (L : Library W) := (patterns.map (amount L)).sum

theorem Rows.bound (h : Rows L u B w) :
    m.O.le (m.h.size w) (Padded.width (rate L) B) := by
  obtain ⟨mark,t,ρ,a,g,f,hf,rfl⟩ := h
  have cost (xs : List Tree) (ht : t ∈ xs) : amount L t ≤ (xs.map (amount L)).sum := by
    induction xs with
    | nil => simp at ht
    | cons r xs ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp ht with rfl|e
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih e) (Nat.le_add_left _ _)
  have b := hf.sound (First.matches g) (First.mem g) mark
  exact m.R.trans (Axiom.literal_size (Axiom.rate W) (fun i => (b i).2) _)
    (m.h.discrete.mul_mono _ ((m.R.le ..).mpr (cost patterns (First.mem g))))

end
end SIT.Sharp.Recast.Node.Bind
