import Rank.Outside

/-!
# Every printed position lies in a checked block
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U} {L : Marks w} {I : m.Source}


structure Ends (I : m.Source) (U : Theory) (w : Text h) (i : m.X) (r : m.Page) : Prop where
  input : r.toInput = I
  block : Block w r
  sep : Bar w i
  start : r.b = 0 ∨ ∃ j, j+1=r.b ∧ I.marks j
  before : ∀ j, r.b ≤ j → j < i → ¬ I.marks j
  eq : r.top = i+1
  ok : r.lines U

theorem ending (e : I.p = w.code) (z : Legal w) (l : i < size w) :
    I.ending U i ↔ ∃ r, Ends I U w i r := by
  have u : i+1 ≤ m.R.len I.p := by rw [e]; exact (step l).trans (width_le w)
  rw [Input.ending,up (le_self_add.trans u),lsucc]
  simp only [up u]
  constructor
  · rintro ⟨b,d,t,g,q⟩
    rw [all_cons,all_cons,all_cons,all_cons,all_cons,all_nil,and_true,
      first_block e (d.trans l.le),windowL,e] at q
    obtain ⟨s,a,k,f,c,_,y⟩ := q
    obtain ⟨j,h',v⟩ := y
    obtain ⟨o,p,x⟩ := v
    let r : m.Page := ⟨I,b,t,c,j,o⟩
    have y : r.top = i+1 := f
    rw [← e] at h' p
    have h1 : r.group ≤ m.R.len r.p := h'
    have h2 : r.page ≤ m.R.len r.p := p
    have t := (region_ok (r := r) (U := U) e (y.le.trans (step l)) z h1 h2).mp x
    exact ⟨r,rfl,t.1,s,a,fun j d' v => k j ((v.trans l).le.trans (width_le _)) v d',y,t.2⟩
  · rintro ⟨⟨I',b,t,c,j,o⟩,rfl,q,s,a,k,f,x⟩
    have h1 : b+t=i+1 := f
    have sz : 3 ≤ t := q.setup.size
    have le : b ≤ i := by counting
    refine ⟨b,le,t,by counting [nn b],?_⟩
    rw [all_cons,all_cons,all_cons,all_cons,all_cons,all_nil,and_true,
      first_block e (le.trans l.le),windowL]
    refine ⟨?_,a,fun j _ v d => k j d v,h1,c,q.setup.hroom,?_⟩
    · rw [e]; exact s
    refine ⟨j,q.setup.groom,?_⟩
    exact ⟨o,q.setup.proom,(region_ok q.eq q.high z q.setup.groom q.setup.proom).mpr ⟨q,x⟩⟩

theorem covering (e : I.p = w.code) (z : Legal w)
    (f : ∀ i, i < size w → I.marks i → I.ending U i)
    (m' : j < size w) (u : I.marks j) (l : i ≤ j) :
    ∃ r, Block w r ∧ r.b ≤ i ∧ i < r.top ∧ r.lines U := by
  have d : m.Scan (fun a => i ≤ a ∧ I.marks a) :=
    ((Local.fixed i).le (Local.id m)).and (scan_mark I)
  obtain ⟨k,v,⟨y,p⟩,h⟩ := d.least ((size_small w).mono m'.le) ⟨l,u⟩
  have b := v.trans_lt m'
  obtain ⟨r,g⟩ := (ending e z b).mp (f k b p)
  refine ⟨r,g.block,?_,y.trans_lt (by rw [g.eq];exact lt_add_one _),g.ok⟩
  rcases g.start with a|⟨j,a,u⟩
  · rw [a]; exact nn _
  · rw [a.symm]
    have eq : r.b+r.m=k+1 := g.eq
    have jk : j < k := by counting [g.block.setup.size]
    exact step (lt_of_not_ge (fun t => h j jk ⟨t,u⟩))


end
end Rank.Print

