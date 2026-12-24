import SIT.FragModalMatches
import SIT.FragNodeExact

/-!
# Completing chronological replay from the two local proof tasks

Once certificates for the checked description table and local axiom
blocks are available, the cache and generalization blocks are automatic.
All exponents are chosen before the input, its model, and the first pass.
-/
namespace SIT.FragPositive.Binary
open Semantics FragBuss FragDef FragNode FragNode.Pass FragNode.Names FragModal FragModal.Replay
open FragCheck.GuardBridge (base schema labels_def)
open FragName.Templates (Certificates)
open Words
noncomputable section
variable {i d C : Nat} {W : List Nat} {D : Type} {R : Ops D}
    {H : R.Models i} {hi : 1 ≤ i} {n : D} {p t : H.ring.Word}

theorem printed_star (H : R.Models i) (hi : 1 ≤ i) (E : Fm) :
    lifted (m := bundle H hi) (hp hi) i (H.ring.word (word E)) =
    H.ring.word (word (UniformB.star (checker i) E)) := by
  unfold lifted
  rw [liftPattern,Model.print,Model.print,Model.print,Model.print_embed]
  simp only [UniformB.star,word]
  change _ = H.ring.word ([.all] ++ (varWord 0 ++ ([.imp] ++ (word E ++ word
    (UniformB.provAt (checker i))))))
  simp only [FragWord.word_append H.ring (H.ind.weak hi)]
  rfl

theorem read_last (h : Full W d (m := words H hi) n p t) (A : Fm)
    (room : Marking.height A ≤ d) (last : (stream H hi).member p (H.ring.word (word A))) :
    read H hi t (H.ring.word (word A)) =
      H.ring.word (word (UniformB.star (checker i) (desc W A))) := by
  have l := Pass.final_lookup (m := words H hi) (W := W) (d := d) h.1 h.2 A room last
  exact (congrArg (lifted (m := bundle H hi) (hp hi) i) (h.read_eq l)).trans
    (printed_star H hi _)

theorem read_sig {Γ : Ctx D} (ht : WNum H Γ (fun _ => t))
    (uniq : (stream H hi).uniqueKeys t) : LiftSig H Γ (read H hi t) := by
  have eq : read H hi t = fun a =>
      Model.print (m := (H.weaken hi).toGraphModel) (FragBuss.positive (Nat.le_refl _))
        (fun _ => value (stream H hi) t a) (liftPattern (checker i)) := by
    funext a
    exact (print_transfer H hi (fun _ => value (stream H hi) t a)
      (liftPattern (checker i))).symm
  rw [eq]
  intro Θ ψ e a b ha hb
  have hw : WNum (H.weaken hi) Γ (fun _ => t) := ⟨ht.scale,ht.raw⟩
  exact LiftSig.tablePrint (Nat.le_refl 1) hw uniq (liftPattern (checker i)) e
    (a := a) (b := b) ⟨ha.scale,ha.raw⟩ ⟨hb.scale,hb.raw⟩

theorem ready (hi : 1 ≤ i) (lib : Library i W) (names : Certificates (hp hi) i hi W C)
    (B k d : Nat) (A : Fm) (room : Marking.height A ≤ d) :
    ∃ J, ∀ {D : Type} {R : Ops D} (H : R.Models i) {p t q : H.ring.Word},
      (stream H hi).accept (table H hi) p (H.ring.word (word A)) →
      Full W d (m := words H hi) (power H.ring p.scale k) p t →
      Pass.invariant (m := words H hi) i t q → R.le q.scale (power H.ring p.scale k) →
      Axioms H hi B p t q →
      Ready (T := T i) H (base H FragU.cleanLength (length_meaning H hi))
        (schema H FragU.cleanLength (length_meaning H hi)) (hp hi) (table H hi) A
        (UniformB.star (checker i) (desc W A)) k J p := by
  let K := C + Pass.cost W + Names.cost W
  obtain ⟨j,r⟩ := finite_rate (lib.kit hi) K K
  let J := j + B + lineCost i W
  have raise : UniformRate (lib.kit hi) K K J := by
    intro m f c q a y g z
    exact (r c g z).raise (by unfold J; omega)
  refine ⟨J,?_⟩
  intro D R H p t q src full inv lq ax
  have good : Good (m := bundle H hi) (hp hi) (table H hi) q := by
    have valid := inv.1
    unfold Pass.good Pass.labels words at valid
    rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi)] at valid
    exact valid
  have steps := match_lines (H := H) (hi := hi) full src.1 inv.2 lib names
    (K := K) (by unfold K; omega) (by unfold K; omega) (by unfold K; omega)
    (by unfold J; omega) (by unfold J; omega) raise ax
  let Γ : Ctx D := ⟨Unit,0,fun _ _ => True,fun _ _ _ _ => trivial⟩
  have hx : Γ.sat (fun _ => R.zero) () := trivial
  apply Ctx.withWord (H := H) hx t
  intro Δ s e τ x hy ht
  exact ⟨Δ,τ,x,read H hi t,q,hy,
    (labels_def H hi FragU.cleanLength (length_meaning H hi) Δ).sig,
    read_sig (hi := hi) ht full.1.2.1,steps,good,lq,
    read_last (H := H) (hi := hi) full A room ((stream H hi).accept_member _ src)⟩

end
end SIT.FragPositive.Binary
