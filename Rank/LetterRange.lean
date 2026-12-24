import Rank.RuleBudget

/-!
# Semantic implication for formulas using finitely many of any family of letters
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {P Q : Type} {f : P → T m} {A B : Form P}


open Form Sharp.Recast
omit [Engine.Wide m] in
def used : Form P → List P
  | .atom _ => []
  | .hole i _ => [i]
  | .imp a b | .iff a b => used a ++ used b
  | .neg a | .all _ a | .bd _ _ a => used a

def remap (g : P → Q) (A : Form P) : Form Q := A.subst (fun i j => hole (g i) j)

omit [Engine.Wide m] in
theorem change_wf (g : P → Q) (A : Form P) : (remap g A).WF ↔ A.WF := by
  unfold remap
  induction A <;> simp_all [subst,WF]

omit [Engine.Wide m] in
theorem change_sat {D : Type} (M : Str D) (U : Q → D → Prop) (σ : Val D) (g : P → Q)
    (A : Form P) : Aux.sat M U σ (remap g A) ↔ Aux.sat M (fun i => U (g i)) σ A := by
  unfold remap
  induction A generalizing σ <;> simp_all [subst,Aux.sat]

omit [Engine.Wide m] in
theorem same_sat {D : Type} (M : Str D) {U V : P → D → Prop} (σ : Val D)
    (r : ∀ i ∈ used A, U i=V i) : Aux.sat M U σ A ↔ Aux.sat M V σ A := by
  induction A generalizing σ with
  | atom => rfl
  | hole i => simp only [Aux.sat,r i (by simp [used])]
  | imp x y p q | iff x y p q =>
    have a : ∀ i ∈ used x, U i = V i := fun i h => r _ (List.mem_append_left _ h)
    have b : ∀ i ∈ used y, U i = V i := fun i h => r _ (List.mem_append_right _ h)
    simp only [Aux.sat,p _ a,q _ b]
  | neg _ p | all _ _ p | bd _ _ _ p => simp only [Aux.sat,p _ r]

theorem change_print {d : Q → T m} {g : P → Q}
    (r : ∀ i ∈ used A, d (g i)=f i) : write d (remap g A) = write f A := by
  induction A with
  | atom => rfl
  | hole i x =>
    have e := r i (by simp [used])
    change ink d (insertAt (g i) x) = ink f (insertAt i x)
    unfold insertAt Logic.atVar
    split
    · exact e
    · exact congrArg (fun u => al (letter m 0) (im (Warp.std m (Form.eq 0 x)) u)) e
  | imp x y p q =>
    have a := p (fun i h => r _ (List.mem_append_left _ h))
    have b := q (fun i h => r _ (List.mem_append_right _ h))
    exact congrArg₂ im a b
  | iff x y p q =>
    exact congrArg₂ bi (p fun _ h => r _ (List.mem_append_left _ h))
      (q fun _ h => r _ (List.mem_append_right _ h))
  | neg _ p => exact congrArg ng (p r)
  | all i _ p => exact congrArg (al (letter m i)) (p r)
  | bd i j _ p => exact congrArg (Warp.bd (letter m i) (letter m j)) (p r)

theorem Letters.validity [Nonempty P] (l : Letters s f) (w : A.WF)
    (sem : ∀ (d : Outside) (U : P → d.D → Prop) σ, Aux.sat d.M U σ A) :
    Told s f A := by
  classical
  let g := (used A).idxOf
  let b : ℕ → P := fun i => (used A)[i]?.getD (Classical.arbitrary P)
  have eq : ∀ i ∈ used A, b (g i)=i := by
    intro i e
    simp [g,b,List.getElem?_idxOf e]
  let c : ℕ → T m := fun i => f (b i)
  have u : Letters s c :=
    ⟨⟨l.large,fun _ => l.fits _,fun _ => l.valid _⟩,fun _ => l.vac _⟩
  have k := (change_wf g A).mpr w
  have d : Derive (remap g A) :=
    complete_aux k (fun x U σ => (change_sat x.M U σ g A).mpr (sem x _ _))
  unfold Told
  rw [← change_print (f := f) (d := c) (g := g) (A := A)
    (fun i p => congrArg f (eq i p))]
  exact u.derive d k


end
end Rank.Gap

