import SIT.FragGBindLibrary
import SIT.FragGBindEquates
import SIT.FragGBindAccess
import SIT.FragGBindSides
import SIT.FragGBindTail

/-! # Guarded universal certificates in the table pass

A fixed template is fed with the equation blocks of the marked guard,
the stored rank certificate on the body, and the required side conditions.
The finite maximum of the template costs is independent of the model.
-/
namespace SIT.FragNode.GBind
open FragScan FragBuss FragPositive Names FragModal FragModal.Replay
open FragName.Templates (wrap headers Separation)
open FragNode.Pass
open FragScan.Grammar (tallies)
noncomputable section
variable {i : Nat} {D : Type} {R : Ops D} {H : R.Models i} {hi : 1 ≤ i}
    {W : List Nat} {t q a : H.ring.Word} {u : Tree} {ρ : Nat → H.ring.Word}
    {z f : P → H.ring.Word} {E K : Nat}
local notation "μ" => words H hi
local notation "M" => bundle H hi

def RateFor (hi : 1 ≤ i) (W : List Nat) (E : Nat) :=
  ∃ A B C J K : Nat, ActiveProof hi W A ∧ Separation (hp hi) i hi W B ∧
    (∀ u ∈ patterns, ∀ s ∈ u.nodes, Equates hi W C s) ∧ TailCost hi W J ∧
    A ≤ K ∧ B+B ≤ K ∧ C ≤ K ∧ J ≤ K ∧
    ∀ u ∈ patterns, ∀ r ∈ requests i, guarded r →
      FragCalc.Stable.Rate (hp hi) (Pass.cost W) K E (assumptions isActive W i u r) (output W i r)

theorem budget (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) → ∃ E, RateFor hi W E := by
  obtain ⟨xs,hx⟩ := active_blocks hi
  obtain ⟨ys,hy⟩ := FragCheck.GuardBridge.distinguished hi FragU.cleanLength
  obtain ⟨zs,hz⟩ := library hi isActive
  refine ⟨xs++ys++zs,?_⟩
  intro W hw cov
  obtain ⟨A,active⟩ := hx W hw (fun a p => cov a (by simp [p]))
  obtain ⟨_,B,_,_,_,sep,_,_⟩ := hy W hw (fun a p => cov a (by simp [p]))
  obtain ⟨C,eqs⟩ := equations hi hw active
  obtain ⟨J,tail⟩ := tail_cost hi W
  let K := A+B+B+C+J
  obtain ⟨E,r⟩ := hz W hw (fun a p => cov a (by simp [p])) (Pass.cost W) K
  refine ⟨E,A,B,C,J,K,active,sep,eqs,tail,?_,?_,?_,?_,r⟩ <;> unfold K <;> omega

theorem stored {b X : H.ring.Word} {j : P}
    (inv : invariant (m := μ) i t q) (ap : Apply H hi W f z X)
    (l : (μ).stream.lookup t b (z j)) (r : Request) (mem : r ∈ requests i)
    (need : needed (m := μ) i b r) :
    Block H hi W f q X K (NodeCert.cert (test i r) (Form.hole j)) := by
  unfold Block
  rw [print_cert ap]
  obtain ⟨w,hw⟩ := l
  have g := inv.2 w _ _ hw r mem need
  rw [Binary.cert_transfer H hi] at g
  exact Available.earlier g _ _

theorem print_output {X : H.ring.Word} (ap : Apply H hi W f z X) (r : Request) :
    Model.print (m := M) (hp hi) f (output W i r) =
      line (m := M) (hp hi) (test i r) (Binary.combine (m := M) (hp hi) W .all (z binderKey) (z tailKey)) := by
  rw [output,line_print (hp hi),raw,Equation.print2 (hp hi) _ _ _ rfl]
  rw [← ap.eq,← ap.eq]
  rfl

theorem produce (rate : RateFor hi W E) (inv : invariant (m := μ) i t q)
    (pat : u ∈ patterns) (valid : Valid (m := μ) u ρ) (rd : Read (m := μ) W t ρ a u z)
    (r : Request) (req : r ∈ requests i) (guard : guarded r)
    (need : needed i (m := μ) ((μ).R.word [.all] ⋄ ρ 0 ⋄ (μ).R.word [.imp] ⋄ u.eval ρ ⋄ a) r)
    (fa : tallies.form (μ) a) (fg : tallies.form (μ) (u.eval ρ)) :
    Gives (m := μ) i E q ((μ).R.word [.all] ⋄ ρ 0 ⋄ (μ).R.word [.imp] ⋄ u.eval ρ ⋄ a)
      (Binary.combine (m := M) (hp hi) W .all (z binderKey) (z tailKey)) r := by
  obtain ⟨A,B,C,J,K,active,sep,eqs,tc,la,lb,lc,lj,rates⟩ := rate
  obtain ⟨f,ap⟩ := select (H := H) (hi := hi) rd
  obtain ⟨rank,rneed,extra⟩ := access valid r req guard need fa fg
  let X := (μ).R.word [.all] ⋄ ρ 0 ⋄ (μ).R.word [.imp] ⋄ u.eval ρ ⋄ a
  have c := FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi)
  have hq := inv.1
  unfold good labels at hq
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi)] at hq
  unfold Gives labels
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi),Binary.cert_transfer H hi]
  have em := rates u pat r req guard c (f := f) (q := q) (a := X) hq ap.form ap.clean ap.cost
  rw [print_output ap] at em
  apply em
  intro F hF
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hF
  change Block H hi W f q X K b
  simp only [inputs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_filter] at hb
  rcases hb with (((rfl|rfl|rfl|rfl|rfl)|⟨j,hj,rfl⟩)|⟨j,⟨hj,ne⟩,rfl⟩)|⟨s,hs,rfl⟩
  · unfold Block
    rw [print_cert ap]
    exact active.available (H := H) rd.binder valid.1
      (input_le hi (H := H) (u := u) (ρ := ρ) (a := a) 0 (Or.inr rfl)) la
  · exact stored inv ap rd.tailLookup .form (by simp [requests]) trivial
  · exact stored inv ap rd.bodyLookup .form (by simp [requests]) trivial
  · exact stored inv ap rd.bodyLookup _ rank rneed
  · exact (tc u pat (q := q) (H := H) rd ap).raise lj
  · exact stored inv ap rd.tailLookup j (extra j hj).1 (extra j hj).2
  · exact sides hi W sep lb valid rd ap.eq j hj (by simpa using ne)
  · exact (eqs u pat s hs (H := H) (q := q) valid rd ap hs).raise lc

end
end SIT.FragNode.GBind
