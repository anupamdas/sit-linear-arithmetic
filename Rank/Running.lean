import Rank.Group

/-!
# Producing a checked group query from the stored rows
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Blocks.Plain.Channel} {L : Book r c} {a b j y x z : m.X} {t : ℕ → m.X}

open Blocks.Plain

theorem Setup.running (s : Setup r) : r.running c t a b x j ↔
    (a+j*r.h < b → ∃ z, z ≤ r.h ∧ ∃ w, w ≤ r.h ∧ ∃ y, y ≤ r.group ∧
      min (a+j*r.h+r.h) b = a+j*r.h+z ∧
      r.partialCount c (a+j*r.h) z w ∧ r.previous t j y ∧
      r.atTotal t j (y+w) ∧ (b ≤ a+j*r.h+r.h → x=y+w)) := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.running,up s.hroom,up s.groom,shorter_iff]

theorem Setup.groupPrefix (s : Setup r) :
    r.groupPrefix c a b x ↔ a ≤ b ∧ b ≤ r.m ∧ b ≤ a+r.group ∧ x ≤ r.m ∧
      (a = b → x = 0) ∧ ∃ t : ℕ → m.X, (∀ j, j < 32 → m.R.len (t j) ≤ r.ell) ∧
        (∀ j, t (32+j) = 0) ∧ ∀ j, j < r.group → r.running c t a b x j := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.groupPrefix,s.chunks,before s.groom]

theorem Setup.prev_unique (s : Setup r) (l : j ≤ r.group)
    (a : r.previous t j x) (b : r.previous t j y) : x = y := by
  rcases (nn j).eq_or_lt with e|e
  · subst j
    exact (s.prev_zero.mp a).trans (s.prev_zero.mp b).symm
  obtain ⟨i,rfl⟩ := pred e
  rw [s.prev_succ (step_iff.mp l)] at a b
  exact s.total_unique a b

theorem Range.build (g : Range r a b) (s : Setup r) (cl : Clean r)
    (tape : r.tableOK c) (u : m.Upper) (d : L.Delta a b x) :
    r.groupPrefix c a b x := by
  obtain ⟨t,l,p,atT⟩ := g.totals s L u
  refine s.groupPrefix.mpr ⟨g.le,g.room,g.cap,d.bound,?_,t,l,p,?_⟩
  · rintro rfl; exact d.unique (L.self _)
  intro j jg
  refine s.running.mpr fun b' => ?_
  obtain ⟨z,hz,zh,zb,rh⟩ := g.advance s b'
  obtain ⟨y,dy,_⟩ := L.diff (show a ≤ a+j*r.h from le_self_add) (b'.le.trans g.room)
  obtain ⟨w,dw,wz⟩ := L.diff (show a+j*r.h ≤ a+j*r.h+z from le_self_add)
    (zb.trans g.room)
  refine ⟨z,zh,w,((add_le_add_iff_left _).mp wz).trans zh,y,g.bound dy le_self_add b'.le,
    rh,(s.partial_iff cl L tape (g.piece s b') hz zh (zb.trans g.room)).mpr dw,?_,
    atT _ b' _ (by rw [rh]; exact dy.join dw),?_⟩
  · rcases (nn j).eq_or_lt with e|e
    · subst j
      rw [zero_mul,add_zero] at dy
      exact s.prev_zero.mpr (dy.unique (L.self _))
    obtain ⟨k,rfl⟩ := pred e
    rw [show a+(k+1)*r.h = a+k*r.h+r.h by ring] at dy b'
    refine (s.prev_succ (by counting)).mpr (atT _ ?_ _ ?_)
    · counting [nn r.h]
    · rw [min_eq_left b'.le]
      exact dy
  · intro e
    rw [min_eq_right e] at rh
    exact d.unique (by rw [rh]; exact dy.join dw)

def Accum (L : Book r c) (a b x : m.X) (t : ℕ → m.X) (j : m.X) :=
  (b ≤ a+j*r.h → L.Delta a b x) ∧
    (a+j*r.h < b → ∃ y, y ≤ r.group ∧ r.previous t j y ∧ L.Delta a (a+j*r.h) y)

theorem Setup.accum (s : Setup r) (L : Book r c) (a b x : m.X) (t : ℕ → m.X) :
    m.Scan (Accum L a b x t) := by
  unfold Accum
  apply Scan.and (by scanning)
  apply Scan.imp (by scanning)
  apply s.small_g.ex
  apply Scan.and
  · apply Local.previous <;> scanning
  · apply L.delta <;> scanning


end
end Rank.Engine

