import Blocks.Witness

/-!
# The very same certificate in an upper model and a subdomain

The equivalence below requires domain membership of the supplied
witnesses. It does not commute existential proof checks with the
subdomain in the absence of that hypothesis.
-/

namespace Blocks
open SIT SIT.FragBuss SIT.Semantics SIT.FragLengthGraph SIT.FragPresentation
variable {D : Type} {R : Ops D} (U : Domain R) {s : Scheme} {t : Graph.Test}

theorem Domain.absolute_small (h : U.Lengths) {a : Formula}
    (p : OnlyLengths a) (σ : Val U.El) :
    U.ops.sat σ a ↔ R.sat (U.lift σ) a := by
  apply U.absolute p
  intro t ht τ y hy
  cases t with
  | len t =>
    rw [Ops.eval,← U.eval] at hy
    exact h (U.ops.eval τ t).2 hy
  | _ => contradiction

theorem Domain.pair (x y : U.El) : U.lift (Blocks.pair x y) = Blocks.pair x.val y.val :=
  pair_map Subtype.val x y

theorem Domain.varies {x y : U.El} {σ : Val U.El} {k : Nat} :
    Varies U.ops (Blocks.pair x y) σ k ↔
      Varies R (Blocks.pair x.val y.val) (U.lift σ) k := by
  rw [←U.pair]
  unfold Varies
  simp only [←U.eval,Subtype.ext_iff]
  rfl

theorem Domain.checks (h : U.Lengths) {x y : U.El} {σ : Val U.El} :
    s.Checks U.ops x y σ ↔ s.Checks R x.val y.val (U.lift σ) :=
  and_congr (U.varies) (U.absolute_small h s.sharp _)

theorem Domain.witnesses (h : U.Lengths) (x y : U.El) :
    U.ops.sat (Blocks.pair x y) s.formula ↔
      ∃ σ, (∀ i, U.mem (σ i)) ∧ s.Checks R x.val y.val σ := by
  rw [s.tests]
  constructor
  · exact fun ⟨σ,e⟩ => ⟨_,fun i => (σ i).property,(U.checks h).mp e⟩
  · rintro ⟨σ,r,e⟩
    exact ⟨fun i => ⟨σ i,r i⟩,(U.checks h).mpr e⟩

def Domain.world (b : R.Basic) (g : Means U.ops lengthF) : World :=
  ⟨_,_,U.basic b,g⟩

theorem Domain.box_iff (b : R.Basic) (g : Means U.ops lengthF)
    (h : U.Lengths) (r : Reads s.formula t.check)
    (a : Fm) (τ : Val U.El) :
    U.ops.graphs.sat τ (B t a) ↔
      ∃ p σ, U.mem p ∧ (∀ i, U.mem (σ i)) ∧
        s.Checks R p ((Ground.canon b).emb (Words.code a)) σ := by
  let m := U.world b g
  have z := r.box m a τ
  apply z.trans
  change (∃ p : U.El, U.ops.sat (Blocks.pair p (m.std.emb _)) s.formula) ↔ _
  have e := Ground.coe (Ground.canon b) U m.std (Words.code a)
  simp only [U.witnesses h,e]
  constructor
  · exact fun ⟨p,σ,hp,hc⟩ => ⟨p.val,σ,p.property,hp,hc⟩
  · exact fun ⟨p,σ,u,hp,hc⟩ => ⟨⟨p,u⟩,σ,hp,hc⟩

end Blocks

