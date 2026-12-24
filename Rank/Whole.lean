import Rank.Exact
import Blocks.Flat

/-!
# A single directory parsed directly on the whole word
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {R : Rating h U} {I : m.Source}


theorem final_iff (e : I.p = w.code) :
    I.finalLine (size w) ↔ ∃ s : m.Pos, s.stop+1=size w ∧
      RangeLine w s ∧ s.start < s.stop ∧ ∃ x, At w s x ∧ x.code=I.a := by
  rw [Input.finalLine,e,inside (width_le _)]
  constructor
  · rintro ⟨i,l,y⟩
    rw [bothL,leq,lsucc,inside (l.le.trans (width_le _))] at y
    obtain ⟨p,j,k,d⟩ := y
    rw [bothL,line (s := ⟨j,i⟩) e l] at d
    obtain ⟨x,q⟩ := at_exists w k.le l.le
    exact ⟨⟨j,i⟩,p,d.1.1,k,x,q,(q.spells _).mp d.2⟩
  · rintro ⟨s,t,b,l,x,q,z⟩
    refine ⟨s.stop,b.hi,?_⟩
    rw [bothL,leq,lsucc,inside (b.hi.le.trans (width_le _))]
    exact ⟨t,s.start,l,(bothL ..).mpr ⟨(line e b.hi).mpr ⟨b,l⟩,(q.spells _).mpr z⟩⟩

def Whole (w : Text h) (I : m.Source) (U : Theory) :=
  ∃ r : m.Page, r.toInput = I ∧ r.b=0 ∧ r.m=size w ∧ Block w r ∧ r.lines U

theorem flat_iff (e : I.p = w.code) :
    I.flat U ↔ 3 ≤ size w ∧ I.sizeLimits U (size w) ∧ I.finalLine (size w) ∧
      Legal w ∧ Whole w I U := by
  rw [Input.flat,someL]
  have z : ∀ n, m.lang.hasLength I.p n ↔ n=size w := by
    intro n
    rw [num_iff,e,word_len]
    constructor <;> intro z <;> counting
  have legal (g : 3 ≤ size w) :
      m.lang.before I.p (size w) (fun i => m.lang.up I.p (m.lang.num 13) (m.lang.nibble I.p i)) ↔
        Legal w := by
    have b : (13:m.X) ≤ m.R.len w.code := by rw [word_len]; counting
    rw [e,before (width_le w)]
    simp only [num,Nat.cast_ofNat,up b,token_exists h,Legal]
  rw [show (3:m.X) = m.lang.num 3 from (by rw [num,Nat.cast_ofNat])]
  constructor
  · rintro ⟨n,_,u⟩
    rw [all_cons,all_cons,all_cons,all_cons,all_cons,all_cons,all_nil,z] at u
    obtain ⟨rfl,d,l,q,o,c,_⟩ := u
    have y := (legal d).mp o
    obtain ⟨i,_,j,r',k,t,b⟩ := c
    let r : m.Page := ⟨I,0,size w,i,j,k⟩
    have v : r.top = size w := zero_add _
    have a := (region_ok (U := U) (r := r) e v.le y r' t).mp b
    exact ⟨d,l,q,y,r,rfl,rfl,rfl,a⟩
  · rintro ⟨d,l,q,y,⟨I',a,u,i,j,k⟩,rfl,b,t,v,g⟩
    change a = 0 at b
    change u = size w at t
    subst a u
    refine ⟨size w,by rw [e]; exact width_le _,?_⟩
    rw [all_cons,all_cons,all_cons,all_cons,all_cons,all_cons,all_nil,z]
    exact ⟨rfl,d,l,q,(legal d).mpr y,⟨i,v.setup.hroom,j,v.setup.groom,k,v.setup.proom,
      (region_ok v.eq v.high y v.setup.groom v.setup.proom).mpr ⟨v,g⟩⟩,trivial⟩


end
end Rank.Print

