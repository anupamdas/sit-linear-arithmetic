import Rank.LedgerCertified
/-! # Bounded induction for the labelled word universe -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {Γ : Frame}

open FragCheck.Pattern (Occurs)
variable [Engine.Wide m] {L : MarksOn m} {x y z a b g : T m} {ps fs : List Fm}
open Sharp.MatrixScan
open Sharp.Syntax (matrix_neg matrix_imp matrix_equiv matrix_bd matrix_all)


def SoundAt (L : MarksOn m) (x : T m) :=
  Covers L x → L 2 x.code ∧ (Mat x → L 3 x.code)

theorem covered_iff : Covers L x ↔ ∀ y : T m, size y ≤ size x →
    ∀ a : T m, size a ≤ size x → ∀ b : T m, size b ≤ size x →
    x = a ⋄ y ⋄ b → L 0 y.code := by
  refine ⟨fun h y _ a _ b _ p => h y ⟨a,b,p⟩,?_⟩
  rintro h y ⟨a,b,rfl⟩
  have t : size ((S0 m).cat a ((S0 m).cat y b)) = size a + (size y + size b) :=
    (cat a _).trans (congrArg _ (cat y b))
  exact h y (by rw [t]; exact le_self_add.trans le_add_self)
    a (by rw [t]; exact le_self_add)
    b (by rw [t]; exact le_add_self.trans le_add_self) rfl

theorem readAt {A : Type} [Variables m A] [Boxed m A] {v : A → T m} {i : ℕ}
    (h : m.E (fun u => L i u)) (a : WD v) :
    m.E (fun z => L i (v z).code) := by
  apply a.code.use (r := fun _ x => L i x)
  intro b
  obtain ⟨q,g,d⟩ := h b
  exact ⟨_,g.pre (Local.last _),fun x u => d _ u.2⟩

theorem covered_elem (h : m.E (fun x => L 0 x)) : m.E (fun i => Covers L (text i)) := by
  simp only [covered_iff]
  have t := WD.text (Part.id m).term
  apply WD.all t.size
  apply WD.all t.size.lift
  apply WD.all t.size.lift.lift
  apply E.imp
  · words_elem
  exact readAt h (WD.text (Part.id m).fst.fst.snd.term)

theorem sound_elem (h : ∀ i, m.E (fun x => L i x)) :
    m.E (fun i => SoundAt L (text i)) := by
  have t := WD.text (Part.id m).term
  exact (covered_elem (h 0)).imp ((readAt (h 2) t).and ((mat_elem t).imp (readAt (h 3) t)))

end
end Rank.Gap.Check

