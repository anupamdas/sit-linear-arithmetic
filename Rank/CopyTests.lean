import Rank.Copy

/-!
# Comparisons of two spans and literal tokens
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

namespace Copy
variable (v' : Copy p q a n)
include v'


theorem first (b : s.start < n) (d : Tok) :
    (atOffset a s).first q d ↔ s.first p d := v'.token b d

theorem head (g : 12 ≤ m.R.len p) (f : 12 ≤ m.R.len q) (b : s.start < n) :
    (atOffset a s).head q ↔ s.head p := by
  read_terms [Span.head,up g,up f,atOffset,v'.digits _ b]

theorem same_span (b : s.stop ≤ n) (y : l.stop ≤ n) :
    (atOffset a s).same q (atOffset a l) ↔ s.same p l := by
  rw [Span.same,Span.same,bothL,bothL,offset_width]
  refine and_congr_right fun f => ?_
  have e : s.stop+l.start=l.stop+s.start := f
  read_terms [atOffset,before (b.trans v'.lo),before ((add_le_add_left b a).trans v'.hi),
    add_assoc,add_lt_add_iff_left]
  refine ⟨fun g i _ z => ?_,fun g i _ z => ?_⟩
  · exact (v'.same (z.trans_le b) (by counting)).mp (g _ (by counting [nn a,nn s.start]) z)
  · exact (v'.same (z.trans_le b) (by counting)).mpr (g _ (by counting [nn s.start]) z)

theorem name (b : s.stop ≤ n) :
    (atOffset a s).name q ↔ s.name p := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Span.name,atOffset,inside (b.trans v'.lo),inside ((add_le_add_left b a).trans v'.hi)]
  constructor
  · rintro ⟨j,k,l,r,h,t⟩
    obtain ⟨i,rfl⟩ := diff (le_self_add.trans r)
    have y := (add_lt_add_iff_left _).mp k
    refine ⟨i,y,by counting,by counting,(v'.token (y.trans_le b) _).mp h,?_⟩
    apply (v'.window (y.le.trans b) (H := fun j => m.lang.token q j .tick)
      (fun j _ g => v'.token (g.trans (y.trans_le b)) _)).mp t
  · rintro ⟨i,y,d,r,h,t⟩
    refine ⟨a+i,by counting,by counting,by counting,(v'.token (y.trans_le b) _).mpr h,?_⟩
    apply (v'.window (y.le.trans b) (i := s.start) (F := fun j => m.lang.token p j .tick)
      (H := fun j => m.lang.token q j .tick)
      (fun j _ g => v'.token (g.trans (y.trans_le b)) _)).mpr t

theorem literal (b : s.stop ≤ n) (ts : List Tok) :
    (atOffset a s).literal q ts ↔ s.literal p ts := by
  induction ts generalizing s with
  | nil =>
    rw [Print.literal_nil,Print.literal_nil]
    exact add_right_inj _
  | cons d ts ih =>
    rw [Print.literal_cons,Print.literal_cons,offset_live,atOffset_tail,ih (s := s.tail) b]
    refine and_congr_right fun f => and_congr (v'.first (lt_of_lt_of_le f b) d) Iff.rfl


end Copy


end
end Rank.Engine

