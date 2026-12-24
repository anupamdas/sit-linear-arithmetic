import Rank.KeyRead

/-!
# Totality of the key test with only polynomial induction
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {i j : m.X}


def KeyWork (r : m.Page) (i j : m.X) :=
  ∃ t, t ≤ m.R.len r.p ∧ ∃ v, v ≤ r.m ∧ ∃ x, x ≤ r.m ∧
    m.lang.boundary j v ∧ m.R.len t ≤ 6*v+6*(v+1) ∧
    m.R.len (x+32) ≤ 6*(v+1) ∧ 152*j ≤ x ∧
    r.keyAt t 0 0 ∧ r.keyAt t j x ∧
    ∀ k, k ≤ r.h → k < j → r.keyStep i t k

theorem Setup.work_scan (s : Setup r) (i : m.X) : m.Scan (KeyWork r i) := by
  unfold KeyWork
  apply Local.ex (Local.fixed _)
  apply s.small.ex
  apply s.small.ex
  apply Scan.and
  · apply Local.boundary <;> scanning
  apply Scan.and (by scanning)
  apply Scan.and (by scanning)
  apply Scan.and (by scanning)
  apply Scan.and
  · apply Local.keyAt <;> scanning
  apply Scan.and
  · apply Local.keyAt <;> scanning
  apply s.small_h.all
  apply Scan.imp (by scanning)
  apply Local.keyStep <;> scanning

theorem Setup.work_zero (s : Setup r) (q : 1 < r.h) (i : m.X) : KeyWork r i 0 := by
  have init : r.keyAt 0 0 0 := by
    rw [s.at_key q (nn _) (edge_zero _),mul_zero]
    exact ⟨by rw [lzero]; exact nn _, fun _ _ => by rw [zero_add]⟩
  exact ⟨0,nn _,0,nn _,0,nn _,edge_zero _,by rw [lzero]; exact nn _,
    by rw [zero_add,l32]; norm_num,by simp,init,init,fun _ _ h => (h (nn _)).elim⟩

theorem Setup.work_succ (s : Setup r) (q : 1 < r.h) (c : Clean r)
    (hi : i < r.m) (l : j < r.h) (a : KeyWork r i j) : KeyWork r i (j+1) := by
  obtain ⟨t,_,v,_,x,b,e,gl,cl,cx,g,z,run⟩ := a
  obtain ⟨d,h⟩ := s.recent_exists c hi j
  let y := m.lang.cantor x (d+16)
  have dl := recent_limit h
  have xl : m.R.len (y+32) ≤ 6*(v+v+1+1) := by
    have g₁ := lmono (cantor_larger x (show d+16 ≤ 30 by counting))
    have g₂ := lprod (x+32) (x+32)
    unfold y
    counting
  have yl : m.R.len y ≤ 6*(v+v+1+1) := (lmono le_self_add).trans xl
  have f := edge_double e
  have b' := s.key_value q (step l) f yl
  have sz := s.trace_field q (step l) f
  have sm := (small_ell r).mono (le_self_add.trans sz)
  obtain ⟨u,ul,old,endfield⟩ := glue_end sm (show m.R.len t ≤ 6*(v+v+1) by counting) yl
  rw [show 6*(v+v+1) = 6*v+6*(v+1) by ring] at old
  have fin := (s.at_key q (step l) f).mpr endfield
  refine ⟨u,s.power_cap (ul.trans sz),_,(s.depth q (step l) f).1,y,b'.le,f,ul,xl,?_,
    (s.keyAt_move q l.le e (nn _) old).mp g,fin,?_⟩
  · unfold y
    counting [cantor_lower x (show 16 ≤ d+16 from le_add_self)]
  intro k hk t
  rcases (next_iff.mp t).eq_or_lt with rfl|lt
  · exact s.keyStep_iff.mpr ⟨x,b,d,dl,(s.keyAt_move q l.le e le_rfl old).mp z,h,fin⟩
  exact s.keyStep_move q l.le e lt old (run _ hk lt)

theorem Setup.find_key (s : Setup r) (q : 1 < r.h) (c : Clean r) (hi : i < r.m) :
    ∃ x, x ≤ r.m ∧ r.key i x ∧ r.localWidth*(m.lang.cantor x r.h+1) ≤ r.m := by
  obtain ⟨t,_,v,_,x,b,e,gl,cl,cx,g,z,run⟩ :=
    (s.work_scan i).step_induction s.small_h (s.work_zero q i) (fun _ => s.work_succ q c hi)
  exact ⟨x,b,s.key_iff.mpr ⟨t,gl.trans (s.trace_field q le_rfl e),g,fun _ l => run _ l.le l,z⟩,
    s.address_space q e cl cx⟩


end
end Rank.Engine

