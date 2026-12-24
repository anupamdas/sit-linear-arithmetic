import Rank.Running

/-!
# Every accepted group prefix has its actual arity count
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Blocks.Plain.Channel} {L : Book r c} {a b j y x z : m.X} {t : ℕ → m.X}

open Blocks.Plain

theorem Range.step (g : Range r a b) (s : Setup r) (cl : Clean r)
    (tape : r.tableOK c) (p : r.running c t a b x j) (jl : j < r.group)
    (v : Accum L a b x t j) : Accum L a b x t (j+1) := by
  unfold Accum
  rw [show a+(j+1)*r.h = a+j*r.h+r.h by ring]
  rcases lt_or_ge (a+j*r.h) b with e|e
  · obtain ⟨z,hz,w,_,y,_,d,pc,pr,atT,out⟩ := s.running.mp p e
    obtain ⟨y',_,pr',dy⟩ := v.2 e
    have eq := s.prev_unique jl.le pr' pr
    subst y'
    have pos : 0 < z := by
      have h := lt_min (lt_add_of_pos_right _ s.hp) e
      rw [d] at h
      counting
    have l := (s.partial_iff cl L tape (g.piece s e) pos hz
      (d.ge.trans ((min_le_right ..).trans g.room))).mp pc
    have k : L.Delta a (min (a+j*r.h+r.h) b) (y+w) := by rw [d]; exact dy.join l
    constructor
    · intro le
      rw [min_eq_right le] at k
      rw [out le]
      exact k
    · intro lt
      rw [min_eq_left lt.le] at k
      exact ⟨_,g.bound k (by counting [nn (j*r.h),nn r.h]) lt.le,(s.prev_succ jl).mpr atT,k⟩
  · exact ⟨fun _ => v.1 e,fun h => (h (e.trans le_self_add)).elim⟩

theorem Setup.group_iff (s : Setup r) (cl : Clean r)
    (L : Book r c) (tape : r.tableOK c) (u : m.Upper)
    (g : Range r a b) : r.groupPrefix c a b x ↔ L.Delta a b x := by
  refine ⟨?_,g.build s cl tape u⟩
  intro h
  obtain ⟨_,_,_,_,z,t,_,_,run⟩ := s.groupPrefix.mp h
  suffices Accum L a b x t r.group by
    exact this.1 (g.cap.trans (add_le_add_left (k_le s.hp _) a))
  refine (s.accum L a b x t).step_induction s.small_g ?_
    (fun j l => g.step s cl tape (run j l) l)
  unfold Accum
  rw [zero_mul,add_zero]
  refine ⟨?_,fun _ => ⟨0,nn _,s.prev_zero.mpr rfl,L.self _⟩⟩
  intro e
  have eq := g.le.antisymm e
  rw [z eq,eq]
  exact L.self _

theorem Setup.whole_group (s : Setup r) (cl : Clean r)
    (L : Book r c) (tape : r.tableOK c) (u : m.Upper)
    (a' : Mult r.group a) (l : a < r.m) :
    r.groupPrefix c a (min (a+r.group) r.m) x ↔ L.Delta a (min (a+r.group) r.m) x :=
  s.group_iff cl L tape u ⟨le_min le_self_add l.le,min_le_right ..,min_le_left ..,
    s.groups.1.trans a'⟩


end
end Rank.Engine

