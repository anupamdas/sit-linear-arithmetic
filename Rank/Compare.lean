import Rank.Portions

/-!
# Literal subword comparison and the requested conclusion code
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos}


theorem At.offset_bound (a : At w s x) (l : i ≤ size x) : i ≤ m.R.len w.code :=
  l.trans (le_add_self.trans (a.end_eq.le.trans a.cap))

theorem At.eqSize (a : At w s x) (b : At v t y) :
    s.eqSize t ↔ size x = size y := by
  read_terms [Span.eqSize]
  constructor <;> intro k <;> counting [a.end_eq,b.end_eq]

theorem At.compare (a : At w s x) (b : At v t y) (e : size x = size y) :
    (∀ i, i < size x → m.lang.sameDigit w.code (s.start+i) v.code (t.start+i)) ↔ x = y := by
  constructor
  · intro d
    apply Sharp.digit_ext e
    intro i l z q
    obtain ⟨k,hk⟩ := nibble_exists v (t.start+i)
    have eq := (same_iff ((a.raw l z).mpr q) hk).mp (d i l)
    subst k
    exact (b.raw (show i < size y by rw [← e]; exact l) _).mp hk
  · rintro rfl i l
    obtain ⟨k,hk⟩ := nibble_exists x i
    exact (same_iff ((a.nibble l _).mpr hk) ((b.nibble l _).mpr hk)).mpr rfl

theorem At.same (a : At w s x) (b : At w t y) : s.same w.code t ↔ x=y := by
  rw [Span.same,bothL,a.eqSize b,before a.cap]
  simp only [limp,llt,ladd]
  have e (i : m.X) : s.start+i < s.stop ↔ i < size x := by
    rw [← a.end_eq,add_lt_add_iff_left]
  simp only [e]
  constructor
  · rintro ⟨len,k⟩
    exact (a.compare b len).mp fun i l =>
      k _ (l.trans_le (le_add_self.trans a.end_eq.le)) l
  · rintro rfl
    exact ⟨rfl,fun i _ l => (a.compare b rfl).mpr rfl i l⟩

theorem At.spells_word (a : At w s x) (y : Text h) :
    s.spells w.code y.code ↔ x=y := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Span.spells,Span.size,up a.cap,num_iff]
  have lo : size x ≤ s.stop := le_add_self.trans a.end_eq.le
  have eq (l : size x = size y) :
      (∀ i, i < size x → m.lang.sameDigit w.code (s.start+i) y.code i) ↔ x=y := by
    simpa only [zero_add] using a.compare (At.whole y) l
  constructor
  · rintro ⟨n,_,b,c,d⟩
    have z := add_left_cancel (b.trans a.end_eq.symm)
    subst n
    rw [before (a.offset_bound le_rfl)] at d
    have f : size x = size y := by counting [word_len y]
    exact (eq f).mp d
  · rintro rfl
    exact ⟨_,lo,a.end_eq,word_len _,(before (a.offset_bound le_rfl) _).mpr ((eq rfl).mpr rfl)⟩

theorem At.spells (a : At w s x) (n : m.X) :
    s.spells w.code n ↔ x.code=n := by
  constructor
  · intro e
    have r := e
    rw [Span.spells,up a.cap] at r
    obtain ⟨i,_,f⟩ := r
    have v := (bothL m _ _).mp f
    have b := (num_iff ..).mp ((bothL m _ _).mp v.2).1
    obtain ⟨y,rfl,_⟩ := from_code h b
    exact congrArg RingOps.Word.code ((a.spells_word y).mp e)
  · intro eq
    rw [← eq]
    exact (a.spells_word x).mpr rfl


end
end Rank.Print

