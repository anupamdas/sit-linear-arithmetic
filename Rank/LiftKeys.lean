import Rank.LiftDigits

/-!
# Recovered keys at arbitrary depths
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} 


open Blocks.Rank

theorem lift_keyAt (s : Setup r) (d : 1 < r.h) (g : j ≤ r.h)
    (y : r.keyAt t j x) :
    A.digitKey (V.val t) (V.val j) = V.val x := by
  obtain ⟨v,h⟩ := edge_exists (s.small_h.mono g)
  have u := V.lift_slice ((s.at_key d g h).mp y)
  rw [V.times,V.times,V.num,V.lift_edge h] at u
  have e : A.P (V.val j)-1 = V.val v := by rw [← V.lift_edge h,V.plus,V.vo,add_sub_cancel_right]
  rwa [Binary.digitKey,e]

/-- The digit trace here is external notation for the bits of one
actual supplied key. The long part of the trace is never a Lean list. -/
def Tracks (r : m.Page) (i : m.X) (T : Trail A) :=
  T.h = V.val r.h ∧
    ∀ j, j < r.h → r.recent i j ((T.d (V.val j)).val : m.X)

include V in
theorem lift_digit (b : x ≤ 13) : ∃ d : Digit, (d.val : m.X) = x := by
  have l := V.ve.mpr b
  rw [V.num] at l
  obtain ⟨v,h,u⟩ := A.small_integer (k := 13) (V.int x) (V.nn x)
    (by rw [Nat.cast_ofNat]; exact l)
  exact ⟨⟨v,by omega⟩,V.inj ((V.vn _).trans u.symm)⟩

theorem to_trail (s : Setup r) (h : Unlimited (V.val r.h)) (y : r.key i x) :
    ∃ T : Trail A, V.Tracks r i T ∧ T.final = V.val x := by
  have d : 1 < r.h := V.vt.mp (by rw [V.vo]; exact h.big)
  obtain ⟨t,_,z,st,f⟩ := s.key_iff.mp y
  have digits (k : K) : ∃ d : Digit, ∀ j, V.val j = k → j < r.h →
      r.recent i j (d.val : m.X) := by
    by_cases v : ∃ j, V.val j=k ∧ j < r.h
    · obtain ⟨j,rfl,a⟩ := v
      obtain ⟨_,_,v,b,_,y,_⟩ := s.keyStep_iff.mp (st j a)
      obtain ⟨e,c⟩ := V.lift_digit b
      refine ⟨e,?_⟩
      intro l u _
      rw [V.inj u,c]
      exact y
    exact ⟨tick,fun _ a b => (v ⟨_,a,b⟩).elim⟩
  choose p hp using digits
  have init := V.lift_keyAt s d (Engine.nn _) z
  rw [V.vz] at init
  refine ⟨⟨V.val r.h,V.int _,h,p,V.val t,init,?_,?_⟩,⟨rfl,fun j l => hp _ j rfl l⟩,
    V.lift_keyAt s d le_rfl f⟩
  · intro k v b l
    obtain ⟨j,rfl⟩ := V.full _ v b
    have q := V.vt.mp l
    obtain ⟨a,_,u,_,g,b,e⟩ := s.keyStep_iff.mp (st j q)
    have eq := s.recent_unique b (hp _ j rfl q)
    have step' := V.lift_keyAt s d (step q) e
    rw [V.plus,V.vo,V.lift_pair,V.plus,V.num,eq,V.vn,add_comm _ 16] at step'
    rwa [V.lift_keyAt s d q.le g]
  intro k v b l
  obtain ⟨j,rfl⟩ := V.full _ v b
  rcases (V.ve.mp l).eq_or_lt with rfl|a
  · rw [V.lift_keyAt s d le_rfl f]; exact V.nn _
  obtain ⟨_,_,_,_,g,_⟩ := s.keyStep_iff.mp (st j a)
  rw [V.lift_keyAt s d a.le g]
  exact V.nn _


end
end Rank.Face

