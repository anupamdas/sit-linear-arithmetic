import Rank.LineNumbers

/-!
# Outer bounds, legal nibbles and the last line
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U} {L : Marks w} {I : m.Source}


def Legal (w : Text h) :=
  ∀ i, i < size w → ∃ t, m.lang.token w.code i t

theorem Legal.interval (g : Legal w) (e : r.p = w.code) (u : r.top ≤ size w) :
    Engine.Clean r := by
  intro i l
  rw [e,token_exists h]
  exact g _ ((add_lt_add_left l r.b).trans_le u)

theorem scan_mark (I : m.Source) : m.Scan (fun i => I.marks i) :=
  (Local.fixed I.mask).bit (Local.id m)

theorem first_block (e : I.p = w.code) (l : i ≤ size w) :
    I.firstInBlock i ↔ i=0 ∨ ∃ j, j+1=i ∧ I.marks j := by
  rw [Input.firstInBlock,e,eitherL,leq,zero,inside (l.trans (width_le _))]
  apply or_congr Iff.rfl
  apply exists_congr
  intro j
  rw [bothL,leq,lsucc]
  exact ⟨And.right,fun t => ⟨(lt_add_one j).trans_eq t.1,t⟩⟩

theorem last (e : I.p = w.code) :
    I.last (size w) ↔ ∃ s : m.Pos, s.stop+1=size w ∧ I.marks s.stop ∧
      RangeLine w s ∧ s.start < s.stop ∧ ∃ x, At w s x ∧ x.code=I.a := by
  rw [Input.last,e,inside (width_le _)]
  constructor
  · rintro ⟨i,l,y⟩
    rw [all_cons,all_cons,all_cons,all_nil,leq,lsucc,inside (l.le.trans (width_le _))] at y
    obtain ⟨p,b,⟨j,k,d⟩,_⟩ := y
    rw [bothL,line (s := ⟨j,i⟩) e l] at d
    obtain ⟨x,q⟩ := at_exists w k.le l.le
    exact ⟨⟨j,i⟩,p,b,d.1.1,k,x,q,(q.spells _).mp d.2⟩
  · rintro ⟨s,t,d,b,l,x,q,z⟩
    refine ⟨s.stop,b.hi,?_⟩
    rw [all_cons,all_cons,all_cons,all_nil,leq,lsucc,inside (b.hi.le.trans (width_le _))]
    exact ⟨t,d,⟨s.start,l,(bothL ..).mpr ⟨(line e b.hi).mpr ⟨b,l⟩,(q.spells _).mpr z⟩⟩,
      trivial⟩

theorem channels_iff (r : m.Page) :
    m.lang.every channels r.counters ↔ ∀ c, r.counters c := by
  rw [allL]
  exact ⟨fun y c => y c (by cases c <;> simp [channels]),fun y c _ => y c⟩

theorem region_ok (e : r.p = w.code) (u : r.top ≤ size w) (d : Legal w)
    (v : r.group ≤ m.R.len r.p) (y : r.page ≤ m.R.len r.p) :
    r.ok U ↔ Block w r ∧ r.lines U := by
  rw [Region.ok,all_cons,all_cons,all_cons,all_nil,and_true,channels_iff]
  have z : 4*(r.b+r.m)+1 ≤ m.R.len r.p := by
    rw [e,word_len]
    exact add_le_add (mul_le_mul_of_nonneg_left u (nn 4)) le_rfl
  have l : r.m ≤ m.R.len r.p := by counting [nn r.b,nn r.m]
  rw [shape_iff l v y z]
  exact ⟨fun ⟨s,g,b⟩ => ⟨⟨s,e,d.interval e u,g⟩,b⟩,
    fun ⟨p,b⟩ => ⟨p.setup,p.good,b⟩⟩

theorem proof (e : I.p = w.code) :
    I.proof U ↔ 3 ≤ size w ∧ I.sizeLimits U (size w) ∧ I.last (size w) ∧
      Legal w ∧ ∀ i, i < size w → I.marks i → I.ending U i := by
  rw [Input.proof,someL]
  have z : ∀ n, m.lang.hasLength I.p n ↔ n=size w := by
    intro n
    rw [num_iff,e,word_len]
    constructor <;> intro z <;> counting
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,z]
  rw [show m.R.len I.p = m.R.len w.code from congrArg _ e]
  have v (l : 3 ≤ size w) : I.scan U (size w) ↔ Legal w ∧ ∀ i, i < size w → I.marks i → I.ending U i := by
    rw [Input.scan,e,before (width_le w)]
    · have b : (13:m.X) ≤ m.R.len w.code := by rw [word_len]; counting
      simp only [bothL,limp,num,Nat.cast_ofNat,up b,token_exists h]
      exact ⟨fun p => ⟨fun i d => (p i d).1,fun i d => (p i d).2⟩,
        fun p i d => ⟨p.1 i d,p.2 i d⟩⟩
  constructor
  · rintro ⟨_,_,rfl,a,b,c,d⟩
    exact ⟨a,b,c,(v a).mp d⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨_,width_le w,rfl,a,b,c,(v a).mpr d⟩


end
end Rank.Print

