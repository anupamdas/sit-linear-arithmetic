import Rank.ModelLength

/-!
# Length boundaries without total exponentiation
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {j v w x q t : m.X}


theorem edge (j v : m.X) :
    m.lang.boundary j v ↔ m.R.len v = j ∧ m.R.len (v+1) = j+1 := by
  read_terms [Language.boundary]

theorem edge_exists (i : Small j) : ∃ v, m.lang.boundary j v := by
  obtain ⟨x,e⟩ := i
  rcases (m.basic.msp_iff (x+x+1) j _).mpr rfl with ⟨⟨_,rfl,g⟩,_⟩|⟨v,_,a,b,_⟩
  · change m.R.len (x+x+1) ≤ j at g
    rw [lodd] at g
    exfalso; counting
  exact ⟨v,(edge _ _).mpr ⟨a,b⟩⟩

theorem edge_le (e : m.lang.boundary j v) (h : m.R.len x ≤ j) : x ≤ v := by
  obtain ⟨a,b⟩ := (edge _ _).mp e
  exact next_iff.mp (lreflect (h.trans_lt (by rw [b]; exact lt_add_one _)))

theorem edge_le' (e : m.lang.boundary j v) (h : j ≤ m.R.len x) : v ≤ x+x+1 := by
  exact (lreflect (x := v) (y := x+x+1) (by
    rw [(edge _ _).mp e |>.1,lodd]
    exact h.trans_lt (lt_add_one _))).le

theorem edge_unique (e : m.lang.boundary j v) (g : m.lang.boundary j w) : v = w :=
  (edge_le g ((edge ..).mp e).1.le).antisymm (edge_le e ((edge ..).mp g).1.le)

theorem edge_double (e : m.lang.boundary j v) :
    m.lang.boundary (j+1) (v+v+1) := by
  obtain ⟨a,b⟩ := (edge ..).mp e
  rw [edge,lodd,a,show v+v+1+1 = (v+1)+(v+1) by ring,leven (ne_of_gt (by counting [nn v])),b]
  exact ⟨rfl,rfl⟩

theorem edge_lower (e : m.lang.boundary j v) : j ≤ v :=
  ((edge ..).mp e).1 ▸ lle_self v

theorem edge_zero (m : Engine) : m.lang.boundary 0 0 :=
  (edge ..).mpr ⟨lzero _,by rw [zero_add,lone]⟩

theorem edge_shift (e : m.lang.boundary j v) (z : m.X) :
    m.R.msp z j * (v+1) ≤ z ∧ z < (m.R.msp z j+1)*(v+1) := by
  rcases (m.basic.msp_iff z j _).mpr rfl with ⟨⟨_,rfl,b⟩,d⟩|⟨u,_,a,b,r,t⟩
  · change m.R.msp z j = 0 at d
    rw [d,zero_mul,zero_add,one_mul]
    exact ⟨nn _,next_iff.mpr (edge_le e b)⟩
  · have eq := edge_unique ((edge j u).mpr ⟨a,b⟩) e
    subst u
    exact ⟨r,t⟩

theorem edge_bound (e : m.lang.boundary j v) : Small j := by
  have t := ((edge ..).mp e).1
  exact ⟨v,t.ge⟩

theorem edge_floor (e : m.lang.boundary j v)
    (a : x = q*(v+1)+t) (g : m.R.len t ≤ j) : m.R.msp x j = q := by
  have lo : q*(v+1) ≤ x := by rw [a]; exact le_self_add
  have hi : x < (q+1)*(v+1) := by
    rw [a,add_mul,one_mul,add_lt_add_iff_left]
    exact next_iff.mpr (edge_le e g)
  obtain ⟨l,h⟩ := edge_shift e x
  rcases lt_trichotomy (m.R.msp x j) q with d|d|d
  · exact (h (le_trans (by gcongr; exact step d) lo)).elim
  · exact d
  · exact (hi (le_trans (by gcongr; exact step d) l)).elim

theorem edge_remainder (e : m.lang.boundary j v) (x : m.X) :
    ∃ t, m.R.len t ≤ j ∧ x = m.R.msp x j * (v+1) + t := by
  obtain ⟨l,u⟩ := edge_shift e x
  obtain ⟨t,h⟩ := diff l
  rw [add_mul,one_mul] at u
  have b : t < v+1 := by counting
  exact ⟨t, (lmono (next_iff.mp b)).trans ((edge ..).mp e).1.le,h.symm⟩

theorem Local.boundary {A : Type} [Variables m A] {i z : A → m.X}
    (hi : m.Local i) (hz : m.Local z) : m.Scan (fun x => m.lang.boundary (i x) (z x)) := by
  simp only [edge]
  scanning


end
end Rank.Engine

