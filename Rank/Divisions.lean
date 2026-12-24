import Rank.ScanningTools

/-!
# Small division and rounding
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {t i j w k p : m.X}


def Mult (w i : m.X) := ∃ k, i = k*w
def Roof (t w j : m.X) := Mult w j ∧ t ≤ j ∧ j < t+w
def Floor (i w j : m.X) := Mult w j ∧ j ≤ i ∧ i < j+w

theorem k_le (h : 0 < w) (k : m.X) : k ≤ k*w := by
  exact (mul_one k).symm.le.trans (mul_le_mul_of_nonneg_left (pos_iff.mp h) (nn _))

theorem Mult.zero (w : m.X) : Mult w 0 := ⟨0,(zero_mul _).symm⟩
theorem Mult.self (w : m.X) : Mult w w := ⟨1,(one_mul _).symm⟩
theorem Mult.trans (h : Mult w i) (g : Mult i j) : Mult w j := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨b*a,(mul_assoc ..).symm⟩
theorem Mult.add (h : Mult w i) (g : Mult w j) : Mult w (i+j) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,(add_mul ..).symm⟩
theorem Mult.next (h : Mult w i) : Mult w (i+w) := h.add (Mult.self _)
theorem Mult.gap (h : Mult w i) (g : Mult w j) (l : i < j) : i+w ≤ j := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  have p : a < b := lt_of_not_ge (fun f => l (mul_le_mul_of_nonneg_right f (nn _)))
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right (step p) (nn w)

theorem Mult.pos (h : Mult w i) (l : 0 < i) : w ≤ i := by
  simpa using (Mult.zero w).gap h l

theorem multiple_iff (e : i ≤ m.R.len p) (h : 0 < w) :
    m.lang.multiple p i w ↔ Mult w i := by
  rw [Language.multiple,up e]
  exact ⟨fun ⟨k,_,b⟩ => ⟨k,b⟩,fun ⟨k,d⟩ => ⟨k,(k_le h k).trans d.ge,d⟩⟩

theorem roof_iff (e : j ≤ m.R.len p) (h : 0 < w) :
    m.lang.ceilMultiple p t w j ↔ Roof t w j := by
  read_terms [Language.ceilMultiple,Language.allOf,Language.every,List.foldr_cons,List.foldr_nil,id_eq,multiple_iff e h,Roof]
theorem floor_iff (e : j ≤ m.R.len p) (h : 0 < w) :
    m.lang.gridPoint p i w j ↔ Floor i w j := by
  read_terms [Language.gridPoint,Language.allOf,Language.every,List.foldr_cons,List.foldr_nil,id_eq,multiple_iff e h,Floor]

theorem roof_exists (b : Small t) (h : 0 < w) : ∃ j, Roof t w j := by
  have d : m.Scan (fun k => t ≤ k*w) := by scanning
  obtain ⟨k,_,l,r⟩ := d.least b (k_le h _)
  refine ⟨k*w,⟨k,rfl⟩,l,?_⟩
  rcases (nn k).eq_or_lt with a|a
  · rw [← a,zero_mul]
    exact h.trans_le le_add_self
  obtain ⟨x,rfl⟩ := pred a
  have z : x*w < t := r x (lt_add_one _)
  rw [add_mul,one_mul]
  gcongr

theorem floor_exists (b : Small i) (h : 0 < w) : ∃ j, Floor i w j := by
  obtain ⟨_,⟨k,rfl⟩,l,r⟩ := roof_exists b.succ h
  obtain ⟨a,rfl⟩ := pred (show 0 < k from by
    by_contra! u
    rw [u.antisymm (nn _),zero_mul] at l
    exact (lt_add_one i) (l.trans (nn _)))
  rw [add_mul,one_mul] at l r
  exact ⟨a*w,⟨a,rfl⟩,by counting,step_iff.mp l⟩

theorem Roof.unique (h : Roof t w i) (g : Roof t w j) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (g.2.2 ((add_le_add_right h.2.1 _).trans (h.1.gap g.1 l))).elim
  · exact l
  · exact (h.2.2 ((add_le_add_right g.2.1 _).trans (g.1.gap h.1 l))).elim

theorem Floor.max (h : Floor i w j) (d : Mult w k) (b : k ≤ i) : k ≤ j :=
  le_of_not_gt (fun g => h.2.2 ((h.1.gap d g).trans b))

theorem Floor.unique (h : Floor i w j) (g : Floor i w k) : j = k :=
  (g.max h.1 h.2.1).antisymm (h.max g.1 g.2.1)

theorem Floor.nested (h : Floor i w j) (g : Floor i p k) (d : Mult w p) :
    Floor j p k := ⟨g.1,h.max (d.trans g.1) g.2.1,h.2.1.trans_lt g.2.2⟩

theorem Floor.stop (h : Floor i w j) (g : Floor i p k) (d : Mult w p) :
    j+w ≤ k+p := h.1.gap (d.trans g.1.next) (h.2.1.trans_lt g.2.2)

theorem shorter_iff (a b c : m.X) :
    m.lang.shorter a b c ↔ min a b = c := by
  read_terms [Language.shorter]
  constructor
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact min_eq_left h
    · exact min_eq_right h
  · rintro rfl
    rcases le_total a b with h|h
    · exact .inl ⟨h,(min_eq_left h).symm⟩
    · exact .inr ⟨h,(min_eq_right h).symm⟩


end
end Rank.Engine

