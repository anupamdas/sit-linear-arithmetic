import Bridge.Joint

/-!
# An exponentially closed ambient arithmetic with an ordinary refutation

The intersection of all fixed logarithmic stages is external. It is
initial, has bounded induction, and every element is a binary length.
The refutation belongs to this intersection by the preceding minimization.
-/
namespace SIT.Sharp.Recast
open Semantics Form Words FragBuss
open _root_.Blocks (B B_wf Proves S T PInduction Reads)
noncomputable section

namespace Outside
variable (m : Outside)

def limit : Blocks.Cut m.O where
  mem x := ∀ i, (m.I i).mem x
  one i := (m.I i).one
  initial hx hy i := (m.I i).initial (hx i) hy
  add hx hy i := (m.I i).add (hx i) (hy i)

theorem mult : m.limit.Mult :=
  fun hx hy i => (Blocks.Cut.stages m.h m.poly i).2 (hx i) (hy i)

abbrev intersection := m.limit.domain m.h m.poly m.mult

theorem initial : m.intersection.Initial := m.limit.domain_initial m.h m.poly m.mult

theorem small : m.intersection.BelowLengths :=
  fun x => Blocks.Cut.has_lengths m.h m.poly ⟨x.val,x.property 1⟩

theorem all (i : Nat) : m.intersection.ops.Models i :=
  m.intersection.all_models m.h m.poly m.initial m.small i

def ambient : World := ⟨_,m.intersection.ops,m.all 0,Sharp.means_length (m.all 0)⟩

theorem log_surj (x : m.ambient.D) : ∃ z, m.ambient.O.len z=x := by
  obtain ⟨v,h⟩ := m.small x
  obtain ⟨z,e⟩ := Blocks.Weak.realizes m.h h
  have hz : m.limit.mem z := by
    intro i
    obtain ⟨w,hw,g⟩ := Blocks.Cut.stage_length m.h m.poly i _ ((m.limit.succ x.property) (i+1))
    refine (m.I i).initial hw ?_
    rcases m.h.discrete.total z w with l|l
    · exact l
    exact (m.h.discrete.succ_gt x.val (m.h.discrete.trans g (e ▸ m.h.len_mono l))).elim
  exact ⟨⟨z,hz⟩,Subtype.ext e⟩

theorem take {f : Formula} (b : f.bounded = true) (a : Fm) (x : m.ambient.D) :
    m.ambient.O.sat (Blocks.pair x (m.ambient.R.emb (code a))) f ↔ m.Matrix f a x.val := by
  unfold Matrix
  rw [← Blocks.Ground.coe m.std m.intersection m.ambient.R.toStandard]
  exact (m.intersection.bounded m.initial b (Blocks.pair x (m.ambient.R.emb (code a)))).trans
    (by rw [← Blocks.pair_map (fun u : m.intersection.El => u.val) x _]; exact Iff.rfl)

end Outside

variable {t : SIT.Graph.Test} {f : Formula}

theorem Direct.ambient (e : Direct t) (n : Blocks.Necessitation t)
    (r : Reads f t.check) (b : f.bounded = true) :
    ∃ w : World, (∀ i, w.O.Models i) ∧ (∀ x, ∃ z, w.O.len z=x) ∧
      ∃ u, w.stream.accept (labels w) u (w.R.word (word bot)) := by
  obtain ⟨m,p,hp,h⟩ := e.joint n r b
  let w := m.ambient
  let x : w.D := ⟨p,hp⟩
  have y := (m.take b bot x).mpr h
  have test := (r.test ⟨w.D,w.O,w.h.toBasic,w.hl⟩ _ _).mpr y
  obtain ⟨u,_,q⟩ := (ordinary.at_formula (L := labels) w x bot).mp ((e w _ _).mp test)
  exact ⟨w,m.all,m.log_surj,u,q⟩

end
end SIT.Sharp.Recast

