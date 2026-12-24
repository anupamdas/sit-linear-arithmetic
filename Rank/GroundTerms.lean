import Rank.Certificate

/-!
# Using arbitrary interpretations of unary slots and their singleton certificates
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {P Q : Type} {f : P → T m} {A B : Form P}


open Form Sharp.Recast

theorem Told.mp (p : Told s f (imp A B)) (q : Told s f A) (h : ∀ i, Formed (f i)) :
    Told s f B := Brief.mp p q (write_form h B)

def uniqueAt (l : List P) (A : Form P) : Form P :=
  l.foldr (fun i a => imp (point (hole i)) a) A

omit [Engine.Wide m] in
theorem unique_wf (l : List P) (a : A.WF) : (uniqueAt l A).WF := by
  induction l with
  | nil => exact a
  | cons i l p => exact ⟨point_wf (fun _ => trivial),p⟩

omit [Engine.Wide m] in
theorem unique_sat {D : Type} (M : Str D) (U : P → D → Prop) (σ : Val D)
    (l : List P) : Aux.sat M U σ (uniqueAt l A) ↔
      ((∀ i ∈ l, ∃ z, Ident (U i) z) → Aux.sat M U σ A) := by
  induction l with
  | nil => simp [uniqueAt]
  | cons i l g =>
    change (Aux.sat M U σ (point (hole i)) → Aux.sat M U σ (uniqueAt l A)) ↔ _
    rw [hole_sat,g,List.forall_mem_cons]
    exact Iff.rfl.trans (by tauto)

theorem Letters.clear (h : Letters s f) (p : ∀ i, Brief s (oneFor (f i))) (l : List P)
    (e : Told s f (uniqueAt l A)) : Told s f A := by
  induction l with
  | nil => exact e
  | cons i l g =>
    apply g
    apply Told.mp (A := point (hole i)) e _ h.valid
    exact p i

def pin {D : Type} (τ : P → D) := fun i y => y = τ i

theorem Letters.ground [Nonempty P] (h : Letters s f) (p : ∀ i, Brief s (oneFor (f i)))
    (a : A.WF)
    (e : ∀ (d : Outside) (τ : P → d.D) (σ : Val d.D), Aux.sat d.M (pin τ) σ A) : Told s f A := by
  apply h.clear p (used A)
  apply h.validity (unique_wf _ a)
  intro d U σ
  apply (unique_sat d.M U σ _).mpr
  intro b
  classical
  let τ (i : P) : d.D := if k : i ∈ used A then (b i k).choose else d.O.zero
  refine (same_sat d.M σ (V := pin τ) ?_).mpr (e d τ σ)
  intro i l
  funext z
  unfold pin τ
  rw [dif_pos l]
  exact propext ((b i l).choose_spec z)

theorem Told.conj (h : Letters s f) [Nonempty P] (a : A.WF) (b : B.WF)
    (p : Told s f A) (q : Told s f B) : Told s f (Form.conj A B) := by
  have r : Told s f (imp A (imp B (Form.conj A B))) :=
    h.validity ⟨a,b,a,b⟩ fun d U σ t u => (Aux.sat_conj d.M U σ _ _).mpr ⟨t,u⟩
  exact (r.mp p h.valid).mp q h.valid


end
end Rank.Gap

