import Rank.Rebased

/-!
# Splicing token words while retaining exactly one sentinel
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

theorem boundary4 (m : Engine) : m.lang.boundary 4 15 := by
  obtain ⟨v,g,z⟩ := shifted (edge_zero m) 4
  norm_num at z g
  have eq : v=15 := by counting
  rw [eq] at g
  exact g

theorem digit_and_slice (p i : m.X) :
    ∃ v, m.lang.nibble p i v ∧ Slice p (4*i) 4 v := by
  have e := boundary4 m
  obtain ⟨v,h,l⟩ := edge_remainder e (m.R.msp p (4*i))
  refine ⟨v,(nibble ..).mpr ?_,h,fun j g => ?_⟩
  · rw [show 4*(i+1)=4*i+4 by ring,msp_add _ _ _ (show Small (4:m.X) from nat_small m 4)]
    exact l.trans (by ring)
  · exact (bit_shift p (4*i) j ((edge_bound e).mono g.le)).symm.trans (low e g l)

theorem slice4 : m.lang.nibble p i x ↔ Slice p (4*i) 4 x := by
  obtain ⟨v,g,l⟩ := digit_and_slice p i
  constructor
  · intro e; rw [← nibble_unique g e]; exact l
  intro e; rw [← l.unique e]; exact g

theorem bitCopy (l : Coincide p q 0 (4*a) (4*n)) (b : i < n) (d : m.X) :
    m.lang.nibble p i d ↔ m.lang.nibble q (a+i) d := by
  rw [slice4,slice4,mul_add]
  simpa only [zero_add] using (l.cut (show 4*i+4 ≤ 4*n by counting)).transfer (v := d)

theorem glued_exact (e : m.lang.boundary j v) (g : m.R.len t ≤ j) (b : 0 < q) :
    m.R.len (q*(v+1)+t) = j + m.R.len q := by
  have u : j ≤ m.R.len (q*(v+1)+t) := by
    have v1 : v+1 ≤ q*(v+1)+t :=
      (le_mul_of_one_le_left (nn _) (pos_iff.mp b)).trans le_self_add
    exact le_self_add.trans ((((edge ..).mp e).2).ge.trans (lmono v1))
  have f := lcut _ j u
  rw [edge_floor e rfl g] at f
  exact f.symm.trans (add_comm ..)

theorem splice_word (c : Bundle I U n) (f : Bundle J U k) :
    ∃ q, m.R.len q = 4*(n+k)+1 ∧ Copy I.p q 0 n ∧ Copy J.p q n k := by
  have l : Small (4*n) := c.small.scale 4
  obtain ⟨v,e⟩ := edge_exists l
  obtain ⟨t,h,u⟩ := edge_remainder e I.p
  let p := J.p*(v+1)+t
  have g : 0 < J.p := lreflect (by rw [lzero,f.len]; counting [nn k])
  have a : m.R.len p = 4*(n+k)+1 := by
    rw [glued_exact e h g,f.len]
    ring
  have d : Coincide I.p p 0 (4*0) (4*n) := by
    intro j b
    rw [zero_add,mul_zero,zero_add]
    exact (low e b u).trans (low (x := p) (q := J.p) (t := t) e b rfl).symm
  have y : Coincide J.p p 0 (4*n) (4*k) := by
    intro j b
    rw [zero_add]
    exact (high e ((show Small (4*k) from f.small.scale 4).mono b.le) rfl h).symm
  exact ⟨p,a,⟨c.low,by counting [nn k,nn n],fun i l => (c.good i l).imp
    (fun _ h => h.2),fun _ h => bitCopy d h⟩,f.low,by counting [nn k,nn n],
    fun i l => (f.good i l).imp (fun _ h => h.2),fun _ h => bitCopy y h⟩


end
end Rank.Engine

