import SIT.FragAxiomReady
import SIT.FragPositiveReplay

/-!
# Applying the scheme templates in arbitrary positive models

The two lists of wrapping variables come from standard Hilbert proofs.
Their joint choice is made before the cost bound and before the model.
All assumptions supplied to the final chain are ordinary Hilbert lines.
-/
namespace SIT.FragAxiom
open Form Semantics FragPositive FragNode FragNode.Names Words
open FragName.Templates (wrap Separation)
open FragModal.Model (print)
open FragModal.Replay (Available stream)
open FragNodeEquation (print_pass)
open FragScan.Grammar (tallies)
open FragBuss
noncomputable section

variable {i : Nat} {hi : 1 ≤ i} {D : Type} {R : Ops D} {H : R.Models i}
    {W : List Nat} {k : Nat} {n : D} {p t q : H.ring.Word}
    {ρ f : Env (concrete H hi)}

def Prepared (hi : 1 ≤ i) (W : List Nat) :=
  ∃ C, ∀ {D : Type} {R : Ops D} (H : R.Models i) {k : Nat} {n : D}
    {p t : H.ring.Word} (h : Pass.Full W k (m := words H hi) n p t)
    {ρ : Env (concrete H hi)} {r : Term},
    r.valid → r.flag → r.level ≤ k+1 → r.checks ρ → (stream H hi).member p (r.eval ρ) →
    ∃ f : Env (concrete H hi),
      (∀ j, tallies.form (words H hi) (f j)) ∧
      (∀ j, R.le (f j).scale (FragModal.power H.ring
        (FragModal.Replay.weight (bundle H hi) (r.eval ρ)) (C+1))) ∧
      ∀ j ∈ r.subs, Known h ρ f j ∧
        R.le (j.eval ρ).scale (FragModal.Replay.weight (bundle H hi) (r.eval ρ))

namespace Scheme
variable {s : Scheme} {h : Pass.Full W k (m := words H hi) n p t}
local notation "M" => bundle H hi
local notation "π" => hp hi

theorem printed (hg : s.good) (hr : Known h ρ f s.root) :
    print (m := M) π f ((s.star i).subst (pass W 0)) =
      Binary.read H hi t (s.root.eval ρ) := by
  have e := hr.1
  rw [Term.hit,if_pos hg.2.1] at e
  rw [Binary.read,h.read_eq e,star,subst,subst,subst,subst_embed,print,print,print_pass (hp hi)]
  simp only [Binary.lifted,FragModal.Replay.liftPattern,print,FragModal.Model.print_embed]
  rfl

theorem guards {V L K : Nat} (hg : s.good) (vc : Typed hi W V)
    (sp : Separation π i hi W L) (hn : s.sep ρ)
    (hs : ∀ j ∈ s.root.subs, Known h ρ f j ∧
      R.le (j.eval ρ).scale (FragModal.Replay.weight (M) (s.root.eval ρ)))
    (hv : V ≤ K) (hl : L+L ≤ K) :
    ∀ B ∈ s.ne.flatMap guard, Available (m := M) π (table H hi) K q (s.root.eval ρ)
      (print (m := M) π f (B.subst (pass W 0))) := by
  intro B hb
  obtain ⟨r,hr,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨hx,hy⟩ := hg.2.2.2.1 r hr
  obtain ⟨kx,lx⟩ := hs _ hx
  obtain ⟨ky,ly⟩ := hs _ hy
  exact guard_pair (r := r) vc sp kx.1 ky.1 (hn r hr) lx ly hv hl B hb

theorem use_rate (hi : 1 ≤ i) (prep : ∀ W, Prepared hi W) :
    FragPositive.Replay.Frames hi := by
  intro s hg
  obtain ⟨xs,x⟩ := FragCalc.Stable.emit_template (hp hi) (provable hi hg) 0
  obtain ⟨ys,y⟩ := Names.table_blocks hi
  refine ⟨xs ++ ys,?_⟩
  intro W hw cover
  obtain ⟨_,L,_,_,V,_,sp,_,_,vc⟩ := y W hw (fun j p => cover j (List.mem_append_right _ p))
  obtain ⟨C,lookup⟩ := prep W
  obtain ⟨J,rd⟩ := Term.ready vc hw s.root hg.1 C
  obtain ⟨E,run⟩ := x W (fun j p => cover j (List.mem_append_left _ p)) C (J+V+(L+L))
  refine ⟨E,?_⟩
  intro D R H n A p t q full inv ρ chk sep ha
  have le : s.root.level ≤ Pass.radius A + 1 := by
    have depth := hg.2.2.1
    unfold Pass.radius Marking.depth
    omega
  obtain ⟨f,hf,hs,access⟩ := lookup H full hg.1 hg.2.1 le chk ha
  have hq := inv.1
  unfold Pass.good Pass.labels words at hq
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi)] at hq
  have c := FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi)
  rw [← printed hg (access _ (Term.root_in _)).1]
  apply run c hq hf (fun j => (hf j).1.1.clean) hs
  intro B hb
  obtain ⟨b,hb₀,rfl⟩ := List.mem_map.mp hb
  rcases List.mem_append.mp hb₀ with h|h
  · exact fun v e hv => (rd full inv.2 hf hs chk access b h v e hv).raise (by omega)
  · exact guards hg vc sp sep access (by omega) (by omega) b h

end Scheme
end
end SIT.FragAxiom
