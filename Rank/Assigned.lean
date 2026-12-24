import Rank.Bands

/-!
# Bounded assignments for any joined proof and all its tapes
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

def Normal (I : m.Source) (U : Theory) := ∀ j, U.count ≤ j → I.tapes j = 0

theorem Packet.witness (c : Packet I U n) (g : Normal I U) :
    m.R.sat (Blocks.pair I.p I.a) (functional U) := by
  let σ : Val m.X := fun j => if j < 2 ∨ U.count+2 ≤ j then Blocks.pair I.p I.a j
    else I.tapes (j-2)
  have v : Blocks.Varies m.R (Blocks.pair I.p I.a) σ U.count := by
    refine ⟨fun _ e => if_pos e,?_⟩
    intro j e f
    have b := (c.limits.get (j-2) (by omega)).trans (capacity_le _ _)
    rw [show σ j = _ from if_neg (by omega : ¬(j<2 ∨ U.count+2 ≤ j))]
    exact (lreflect (b.trans_lt c.cap)).le
  have d : (onValues U m.R σ).tapes = I.tapes := by
    funext i
    by_cases e : i < U.count
    · simp only [onValues,e,if_true,σ,if_neg (by omega : ¬(i+2 < 2 ∨ U.count+2 ≤ i+2)),
        Nat.add_sub_cancel]
    · simp only [onValues,e,if_false,g i (Nat.le_of_not_lt e)]
      rfl
  have q : onValues U m.R σ = I := by
    change Input.mk (σ 0) (σ 1) (onValues U m.R σ).tapes = I
    rw [d,v.1 0 (by omega),v.1 1 (by omega)]
    rfl
  rw [functional_iff]
  exact ⟨σ,v,by rw [q]; exact packets.mpr ⟨n,c⟩⟩

theorem unpack (g : m.R.sat (Blocks.pair p x) (functional U)) :
    ∃ I n, Packet I U n ∧ I.p=p ∧ I.a=x := by
  obtain ⟨σ,v,h⟩ := (functional_iff ..).mp g
  obtain ⟨n,f⟩ := packets.mp h
  exact ⟨_,_,f,v.1 0 (by omega),v.1 1 (by omega)⟩

def Attached (I J : m.Source) (a n : m.X) (U : Theory) :=
  ∀ j, j < U.count → Coincide (I.tapes j) (J.tapes j) 0 (capacity a j) (capacity n j)

theorem Attached.mask (h : Attached I J a n U) (l : i < n) :
    J.marks (a+i) ↔ I.marks i := by
  have z := h 0 (by simp [Theory.count]) i l
  rw [zero_add] at z
  exact z.symm

theorem Attached.ink (h : Attached I J a n U) (b : Copy I.p J.p a n)
    (d : 4*(a+n)+1 ≤ m.R.len J.p) (l : Begin J.p a) (z : Print.Flag J a) :
    Ink I J a n U := by
  refine ⟨b,d,l,z,fun _ e => h.mask e,?_,?_,?_,?_⟩
  · intro c
    have t := h _ (show 1+3*channelID c < U.count by have := Input.table_below U c; omega)
    rw [capacity_row,capacity_row] at t
    exact t
  · intro c
    have t := h _ (show 2+3*channelID c < U.count by have := Input.table_below U c; omega)
    rw [capacity_group,capacity_group] at t
    exact t
  · intro c
    have t := h _ (Input.table_below U c)
    rw [capacity_page,capacity_page] at t
    exact t
  intro s k f i e
  have t := h _ (Input.state_below U s k f)
  rw [capacity_state,capacity_state] at t
  have r := t _ e
  rw [zero_add] at r
  exact r.symm

theorem splice_bands (c : Bundle I U n) (g : Bundle J U k) (q : m.X) :
    ∃ L : m.Source, L.p=q ∧ L.a=J.a ∧ Limits L U (n+k) ∧ Normal L U ∧
      Attached I L 0 n U ∧ Attached J L n k U := by
  have h (j : ℕ) : ∃ t : m.X, (U.count ≤ j → t=0) ∧ (j < U.count →
      m.R.len t ≤ capacity (n+k) j ∧ Coincide (I.tapes j) t 0 (capacity 0 j) (capacity n j) ∧
      Coincide (J.tapes j) t 0 (capacity n j) (capacity k j)) := by
    by_cases l : j < U.count
    · have s : Small (32*n) := c.small.scale 32
      obtain ⟨u,z,d,v⟩ := glue_end (s.mono (capacity_le _ _)) (c.limits.get _ l)
        (g.limits.get _ l)
      refine ⟨u,fun e => (not_le_of_gt l e).elim,fun _ =>
        ⟨(capacity_add _ _ _).symm ▸ z,?_,?_⟩⟩
      · simpa [capacity] using d
      intro i r
      rw [zero_add]
      exact (v.2 i r).symm
    exact ⟨0,fun _ => rfl,fun e => (l e).elim⟩
  choose f y z using h
  exact ⟨⟨q,J.a,f⟩,rfl,rfl,Limits.of_get (fun j e => (z j e).1),y,
    fun j e => (z j e).2.1,fun j e => (z j e).2.2⟩


end
end Rank.Engine

