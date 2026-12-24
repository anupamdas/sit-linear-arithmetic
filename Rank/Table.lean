import Rank.Entries

/-!
# Physical construction and the exact four row checks
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Channel} {i j k x : m.X}

open Blocks.Plain

def Prepared (L : Book r c) (t : m.X) :=
  (1 < r.h → ∀ b v, Entry L b v → Slice t b r.localWidth v) ∧
  (∀ b, Sharp.Bit m.R t b → 1 < r.h ∧ r.inRow b)

theorem Setup.table (s : Setup r) (cl : Clean r) (L : Book r c) (u : m.Upper) :
    ∃ t, m.R.len t ≤ r.base + r.m ∧ Prepared L t := by
  by_cases q : 1 < r.h
  · have sm : Small (r.base+r.m) := by
      rw [base]
      exact (((length_small r.p).mono (show r.b ≤ m.R.len r.p by
        counting [s.room,nn r.m,nn r.b])).scale 32).add s.small
    obtain ⟨t,l,z,n⟩ := (s.entries q cl L).store u sm s.small_h
    refine ⟨t,l,fun _ => z,?_⟩
    intro b h
    obtain ⟨_,_,⟨i,a,g,k,w,d,j,hj,rfl,_⟩,p,f⟩ := n _ h
    exact ⟨q,(s.inRow _).mpr ⟨i,a,k,w,g,d,j,hj,p,f⟩⟩
  refine ⟨0,by rw [lzero]; exact nn _,fun a => (q a).elim,?_⟩
  intro b h
  have l := bit_limit h
  rw [lzero] at l
  exact (l (nn b)).elim

theorem Setup.dictionary (s : Setup r) : r.dictionary c k j x ↔
    Slice (r.table c) (r.address k j) r.localWidth x := read_iff s.tape_width

theorem Setup.rowStep (s : Setup r) (b : j < r.h) :
    r.rowStep c i k j ↔ ∃ d, d ≤ 13 ∧ ∃ x, x ≤ j ∧ ∃ y, y ≤ j+1 ∧
      r.recent i j d ∧ r.dictionary c k j x ∧ r.dictionary c k (j+1) y ∧
      m.lang.increment c d x y := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.rowStep,up s.big,up (b.le.trans s.hroom),up ((step b).trans s.hroom)]

theorem Setup.row (s : Setup r) :
    r.row c i ↔ ∃ k, k ≤ r.m ∧ r.key i k ∧
      r.address k r.h + r.localWidth ≤ r.base + r.m ∧ r.dictionary c k 0 0 ∧
      ∀ j, j < r.h → r.rowStep c i k j := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.row,up s.mroom,before s.hroom]

theorem Setup.tableOK (s : Setup r) :
    r.tableOK c ↔ (1 < r.h → ∀ i, i < r.m → r.piece i → r.row c i) ∧
      (∀ b, r.base ≤ b → b < r.stop → Sharp.Bit m.R (r.table c) b →
        1 < r.h ∧ r.inRow b) := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.tableOK,Region.cleanTape,before s.mroom,everyL]
  refine and_congr_right fun _ => ?_
  exact ⟨fun h b l g p => h b (bit_limit p).le ⟨l,g,p⟩,
    fun h b _ t => h b t.1 t.2.1 t.2.2⟩

theorem Prepared.tableOK {L : Book r c} (a : Prepared L (r.table c))
    (s : Setup r) (cl : Clean r) : r.tableOK c := by
  refine s.tableOK.mpr ⟨?_,fun _ _ _ => a.2 _⟩
  intro q i hi piece
  obtain ⟨k,b,p,_⟩ := s.find_key q cl hi
  have val {j x : m.X} (h : j ≤ r.h) (g : Rev L i j x) : r.dictionary c k j x :=
    s.dictionary.mpr (a.1 q _ _ ⟨i,hi,piece,k,b,p,j,h,rfl,g⟩)
  refine s.row.mpr ⟨k,b,p,s.field_fits q cl hi p le_rfl,val (nn _) (.init _ hi.le),?_⟩
  intro j l
  obtain ⟨d,u⟩ := s.recent_exists cl hi j
  obtain ⟨x,f⟩ := Rev.total L hi.le j
  obtain ⟨y,g⟩ := Rev.total L hi.le (j+1)
  exact (s.rowStep l).mpr ⟨d,recent_limit u,x,f.bound.1,y,g.bound.1,u,
    val l.le f,val (step l) g,Rev.succ s u f g⟩


end
end Rank.Engine

