import Rank.Vacancy
import Rank.Guards

/-!
# The bounded-binder side condition on all sorted formulas
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos}


open Sharp.MatrixScan (Closed WellBounds)
def Bounds (s : m.Pos) (p : m.X) :=
  s.split p fun x v => v.split p fun y _ =>
    m.lang.allOf [x.name p,y.name p,m.lang.neg (x.eqSize y)]

def Proper (x : Text h) := ∃ y v p, x = y ⋄ v ⋄ p ∧ y.isName ∧ v.isName ∧ y ≠ v

theorem At.bounds (a : At w s x) : Bounds s w.code ↔ Proper x := by
  unfold Bounds
  refine (a.split_iff _ (fun y v => ∃ d z, v = d ⋄ z ∧ y.isName ∧ d.isName ∧ y ≠ d) ?_).trans ?_
  · intro i y v b d
    apply d.split_iff
    intro j p q f _
    read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,b.name,f.name]
    apply and_congr_right
    intro u
    exact and_congr_right fun e => not_congr (b.eqName f u e)
  · exact ⟨by rintro ⟨y,_,rfl,v,p,rfl,g⟩; exact ⟨y,v,p,rfl,g⟩,
      by rintro ⟨y,v,p,rfl,g⟩; exact ⟨y,_,rfl,v,p,rfl,g⟩⟩

theorem At.distinct (a : At w s x) : s.distinctBounds w.code ↔
    ∀ p q, x = p ⋄ tag h .bd ⋄ q → Proper q := by
  have e : s.distinctBounds w.code ↔
      ∀ i, s.start ≤ i → i < s.stop → m.lang.token w.code i .bd →
        Bounds ⟨i+1,s.stop⟩ w.code := by
    rw [Span.distinctBounds,windowL]
    exact ⟨fun g i l b => g i (b.le.trans a.cap) b l,fun g i _ b l => g i l b⟩
  rw [e]
  constructor
  · rintro f p q rfl
    obtain ⟨i,l,_,_,g⟩ := a.split
    exact g.tail.bounds.mp (f i l g.tag_pos ((g.first g.tag_pos .bd).mpr ⟨_,rfl⟩))
  · intro f i l b k
    obtain ⟨p,v,rfl,_,g⟩ := a.cut l b.le
    obtain ⟨q,rfl⟩ := (g.first b .bd).mp k
    exact g.tail.bounds.mpr (f p q rfl)

theorem At.well_bounds (a : At w s x) (g : Closed x) :
    s.distinctBounds w.code ↔ WellBounds x := by
  rw [a.distinct]
  constructor
  · rintro d ⟨p,u,t,b,f⟩
    obtain ⟨y,v,q,e,k,l,z⟩ := d p _ f
    obtain ⟨rfl,e'⟩ := FragWord.Word.name_prefix (W h).ind b k e
    obtain ⟨rfl,_⟩ := FragWord.Word.name_prefix (W h).ind b l e'
    exact z rfl
  · intro e p q k
    obtain ⟨y,v,t,b,l,rfl⟩ := g p q k
    exact ⟨y,v,t,rfl,b,l,by rintro rfl; exact e ⟨p,y,t,b,k⟩⟩


end
end Rank.Print

