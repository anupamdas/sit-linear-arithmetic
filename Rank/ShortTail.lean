import Rank.Subproof

/-!
# The remaining ordinary proof has logarithmic length
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {I : m.Source} {U : Theory} {l o d : m.X} {N α β γ : K}


theorem short_ceiling (p : Verified w I U) (n : m.X) :
    ∃ d, Ceiling (V.partition p) (V.val n) d := by
  obtain ⟨d,g,b⟩ := maximum_short w I n
  refine ⟨V.val d,?_,?_⟩
  · rcases g with rfl|⟨i,_,q,l⟩
    · exact .inl V.vz
    obtain ⟨v,x⟩ := p.exported q.right ((Engine.nn i).trans_lt q.lt) q.hi
    exact .inr ⟨_,_,_,⟨i,i+d,v,q,x,rfl,rfl,rfl⟩,by rw [V.plus,add_sub_cancel_left,V.vt]; exact l,
      by rw [V.plus,add_sub_cancel_left]⟩
  rintro _ _ _ ⟨i,j,_,q,_,rfl,rfl,_⟩ t
  obtain ⟨a,rfl⟩ := diff q.lt.le
  rw [V.plus,add_sub_cancel_left,V.vt] at t
  rw [V.plus,add_sub_cancel_left,V.ve]
  exact b a ⟨i,q.lt.le.trans q.hi,q,t⟩

def carry (L : Retained w I n) (c : K) := V.val (L.f (Function.invFun V.val c))

theorem carry_val (L : Retained w I n) (i : m.X) : V.carry L (V.val i) = V.val (L.f i) := by
  rw [carry,Function.leftInverse_invFun V.inj i]

theorem tally (p : Verified w I U) (L : Retained w I n) :
    Tally (V.partition p) (V.val n) (V.carry L) := by
  constructor
  · rw [← V.vz,V.carry_val,L.init]
  · rintro _ _ ⟨i,_,_,rfl⟩ ⟨j,_,a,rfl⟩ b
    rw [V.carry_val,V.carry_val]
    have e := V.ve.mpr (L.charge (V.ve.mp b) a)
    rw [V.plus,V.plus] at e
    linarith
  rintro _ _ _ ⟨i,j,_,q,_,rfl,rfl,_⟩ b
  have e : i+n ≤ j := V.ve.mp (by rw [V.plus]; linarith)
  rw [V.carry_val,V.carry_val,L.flat q e]

theorem word_nat (h : m.Upper) (a : Fm) :
    V.val ((W h).R.word (word a)).code = (code a : K) := by
  rw [(W h).R.word_code,emb,V.vn]
  rfl

theorem word_inj {x y : Text h} (e : V.val x.code=V.val y.code) : x=y :=
  FragWord.Word.code_inj (W h).ind (V.inj e)

theorem exporting (p : Verified w I U) (q : Exports (V.partition p) (V.val n) P) :
    Exporting w I n P := by
  intro i j v f z c
  have a := V.ve.mpr z
  rw [V.plus] at a
  obtain ⟨A,b,l⟩ := q _ _ _ ⟨i,j,v,f,c,rfl,rfl,rfl⟩ (by linarith)
  exact ⟨A,b,V.word_inj (l.trans (V.word_nat h A).symm)⟩

theorem short_tail (p : Verified w I U) (R : Rating h U)
    (A : Atlas G P) (s : Threshold G (V.val n) α)
    (a : Present G (V.reading p)) (c : Written w (size w) v) (o : ¬Provided P v) :
    ∃ y, From R P y v ∧ Modest α (V.val (size y)) := by
  obtain ⟨L⟩ := retained w I n
  obtain ⟨d,t⟩ := V.short_ceiling p n
  obtain ⟨e,u⟩ := a.remainder A s t (V.tally p L)
  obtain ⟨y,r⟩ := copy_exists L
  refine ⟨y,r.extract p (V.exporting p e) R c o,?_⟩
  rw [r.len,← V.carry_val]
  exact u


end
end Rank.Face

