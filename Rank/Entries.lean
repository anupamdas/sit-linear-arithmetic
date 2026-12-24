import Rank.Reverse

/-!
# One field for each distinct key and prefix
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Channel} {i j k x v : m.X}

open Blocks.Plain

theorem Setup.piece_iff (s : Setup r) : r.piece i ↔ i < r.m ∧ Mult r.h i := by
  rw [Region.piece,bothL,llt]
  exact and_congr_right (fun l => multiple_iff (l.le.trans s.mroom) s.hp)

theorem Setup.compute_rev (s : Setup r) (L : Book r c) (q : 1 < r.h)
    (hi : i < r.m) (hk : k < r.m) (a : r.key i x) (b : r.key k x)
    (h : j ≤ r.h) : ∃ v, Rev L i j v ∧ Rev L k j v := by
  let F (j : m.X) := ∃ v, v ≤ r.h ∧ Rev L i j v ∧ Rev L k j v
  have d : m.Scan F := by
    unfold F
    apply s.small_h.ex
    apply Scan.and <;> apply Rev.scan <;> first | exact s | scanning
  suffices F j by
    obtain ⟨v,_,t,g⟩ := this
    exact ⟨v,t,g⟩
  refine d.step_induction (s.small_h.mono h)
    ⟨0,nn _,.init _ hi.le,.init _ hk.le⟩ ?_
  rintro l e ⟨v,_,t,g⟩
  obtain ⟨z,u,w⟩ := s.same_digits q a b (e.trans_le h)
  obtain ⟨p,rp⟩ := Rev.total L hi.le (l+1)
  obtain ⟨b,rb⟩ := Rev.total L hk.le (l+1)
  have eq := inc_unique (Rev.succ s u t rp) (Rev.succ s w g rb)
  exact ⟨p,rp.bound.2,rp,eq.symm ▸ rb⟩

theorem local_positive (r : m.Page) : 0 < r.localWidth := by
  rw [localWidth]
  exact zero_lt_one.trans_le le_add_self

theorem fits_local (l : v ≤ r.h) : m.R.len v ≤ r.localWidth := by
  rw [localWidth]
  exact (lmono (show v ≤ 3*r.h+1 by counting [nn v])).trans le_self_add

def Entry (L : Book r c) (b v : m.X) :=
  ∃ i, i < r.m ∧ r.piece i ∧ ∃ k, k ≤ r.m ∧ r.key i k ∧
    ∃ j, j ≤ r.h ∧ b = r.address k j ∧ Rev L i j v

theorem Setup.entries (s : Setup r) (q : 1 < r.h) (cl : Clean r) (L : Book r c) :
    Fields (r.base+r.m) r.h r.localWidth (Entry L) := by
  constructor
  · unfold Entry
    apply s.small.ex_lt
    apply Scan.and
    · read_all [Region.piece,Language.multiple]
      scanning
    apply s.small.ex
    apply Scan.and
    · apply Local.key <;> scanning
    apply s.small_h.ex
    apply Scan.and
    · simp only [address,cantor_eq,tri]
      scanning
    apply Rev.scan s L <;> scanning
  · rintro _ _ ⟨i,hi,_,k,_,h,j,l,rfl,g⟩
    exact ⟨s.field_fits q cl hi h l,g.bound.2,fits_local g.bound.2⟩
  · rintro _ x _ y ⟨i,hi,_,k,_,a,j,l,rfl,g⟩ ⟨i',hi',_,k',_,b,j',_,rfl,f⟩
    by_cases e : m.lang.cantor k j = m.lang.cantor k' j'
    · obtain ⟨rfl,rfl⟩ := unpair e
      obtain ⟨t,z,w⟩ := s.compute_rev L q hi hi' a b l
      exact .inr (.inr ⟨rfl,(g.unique z).trans (w.unique f)⟩)
    rw [address,address,add_assoc,add_assoc,add_le_add_iff_left,add_le_add_iff_left]
    exact (disjoint_product e).imp_right Or.inl

theorem Setup.inRow (s : Setup r) (i : m.X) : r.inRow i ↔
    ∃ t, t < r.m ∧ ∃ k, k ≤ r.m ∧ r.piece t ∧ r.key t k ∧
      ∃ j, j ≤ r.h ∧ r.address k j ≤ i ∧ i < r.address k j+r.localWidth := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.inRow,Region.uses,inside s.mroom,up s.mroom,up s.hroom]


end
end Rank.Engine

