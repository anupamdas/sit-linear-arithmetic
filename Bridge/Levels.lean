import Bridge.Reflected

/-!
# The meaning of the iterated tests on ordinary proofs

The iteration agrees exactly with the successive multiplicative
stabilizers of logarithms. All the tests have the same bounded matrix.
-/
namespace SIT.Sharp.Recast.Outside
open Semantics Form Words FragBuss
open _root_.Blocks (B B_wf Proves S T PInduction Reads)
noncomputable section

variable (m : Outside) {t : SIT.Graph.Test} {f : Formula}
abbrev I (n : Nat) := (Blocks.Cut.stages m.h m.poly n).1

theorem subset (i : Nat) {x : m.D} (h : (m.I (i+1)).mem x) : (m.I i).mem x :=
  Blocks.Cut.stage_subset _ _ _ _ h

theorem shrink {i j : Nat} (le : i ≤ j) {x : m.D} (h : (m.I j).mem x) : (m.I i).mem x := by
  induction le with
  | refl => exact h
  | step le ih => exact ih (m.subset _ h)

theorem depth (i : Nat) (p : m.down.D) :
    (m.down.I i).mem p ↔ (m.I (i+1)).mem (p : m.U.El).val := by
  induction i generalizing p with
  | zero => exact ⟨fun _ => p.property,fun _ => trivial⟩
  | succ i ih =>
    have e (z : m.down.D) :
        (m.down.I i).hasLength z ↔ (m.I (i+1)).hasLength (z : m.U.El).val := by
      constructor
      · rintro ⟨w,u,v⟩
        exact ⟨w.val,(ih w).mp u,v⟩
      · rintro ⟨w,u,v⟩
        let a : m.down.D := ⟨w,m.shrink (Nat.succ_le_succ (Nat.zero_le i)) u⟩
        exact ⟨a,(ih a).mpr u,v⟩
    constructor
    · rintro ⟨k,r⟩
      refine ⟨(e _).mp k,?_⟩
      intro y hy
      have j : (m.I (i+1)).mem y := by
        obtain ⟨x,hx,le⟩ := hy
        exact (m.I _).initial hx
          (m.h.discrete.trans le (Blocks.Weak.len_le m.h m.poly _))
      let a : m.down.D := ⟨y,m.shrink (Nat.succ_le_succ (Nat.zero_le i)) j⟩
      exact (e _).mp (r a ((e a).mpr hy))
    · rintro ⟨k,r⟩
      exact ⟨(e _).mpr k,fun y hy => (e _).mpr (r _ ((e _).mp hy))⟩

def Matrix (f : Formula) (a : Fm) (p : m.D) :=
  m.O.sat (Blocks.pair p (m.std.emb (code a))) f

theorem transfer (hb : f.bounded = true) (a : Fm) (p : m.down.D) :
    m.down.Matrix f a p ↔ m.Matrix f a (p : m.U.El).val := by
  unfold Matrix
  rw [← Blocks.Ground.coe m.std m.U m.down.std]
  exact (Blocks.Cut.absolute m.h m.poly hb (Blocks.pair p (m.down.std.emb (code a)))).trans
    (by rw [← Blocks.pair_map (fun u : m.U.El => u.val) p _]; exact Iff.rfl)

theorem reading (e : Reads f t.check) (hb : f.bounded = true) (a : Fm) (i : Nat)
    (σ : Val m.D) :
    m.M.sat σ (B (stages t i) a) ↔ ∃ p, (m.I i).mem p ∧ m.Matrix f a p := by
  induction i generalizing m with
  | zero =>
    rw [stages,e.box m.toWorld]
    exact exists_congr fun p => ⟨fun k => ⟨trivial,k⟩,fun k => k.2⟩
  | succ i ih =>
    rw [stages,m.boxed _ _ σ (fun _ => m.down.O.zero),ih m.down]
    constructor
    · rintro ⟨p,h,k⟩
      exact ⟨_,(m.depth i p).mp h,(m.transfer hb _ p).mp k⟩
    · rintro ⟨p,h,k⟩
      let v : m.down.D := ⟨p,m.shrink (Nat.succ_le_succ (Nat.zero_le i)) h⟩
      exact ⟨v,(m.depth i v).mpr h,(m.transfer hb _ v).mpr k⟩

end
end SIT.Sharp.Recast.Outside

