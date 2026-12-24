import Rank.WholeDeny
import Rank.TextBase

/-! A short accepted whole proof is already logarithmically short by the page
fields of its single directory. No separator mask is used in this argument. -/

namespace Rank.Face
open SIT SIT.FragBuss SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R)
  {n : m.X} {h : m.Upper} {w : Text h} {P : List Fm} {I : m.Source}

theorem whole_modest (L : Atlas G P) (q : Threshold G (V.val n) (V.val (m.R.len n)))
    (p : I.p = w.code) (z : V.present G w.code) (t : V.present G (I.pages .line))
    (v : I.flat .pind) (a : size w < n) :
    Modest (V.val (m.R.len n)) (V.val (size w)) := by
  obtain ⟨_,_,last,_,r,rfl,g,j,k,_⟩ := (flat_iff p).mp v
  obtain ⟨s,y,c,_,x,d,_⟩ := (final_iff p).mp last
  have e := Whole.top g j
  have kp := V.lift_fields k c (y.trans e.symm) d
  have small := V.vt.mpr (j.trans_lt a)
  have fit := z.length.mono (V.ve.mpr (j.le.trans (width_le w)))
  obtain ⟨_,_,_,_,_,_,_,page,lit,_⟩ := kp.fields
  rw [← j]
  exact (Face.page_small L q small fit t page lit).trans q.big

theorem flat_modest (L : Atlas G P) (q : Threshold G (V.val n) (V.val (m.R.len n)))
    {B : Fm} {σ : Val (V.domain G).El}
    (s : (V.domain G).ops.graphs.sat σ (Flat.box .pind B)) :
    B ∈ P ∨ ∃ w : Text (m := m) V.theory,
      (W V.theory).stream.accept (halfRating V.theory).labels w (wordOf V.theory B) ∧
        Modest (V.val (m.R.len n)) (V.val (size w)) := by
  obtain ⟨t,ρ,y,d,b,e⟩ := (Flat.box_in_domain .pind (V.domain G) V.theory.toBasic
    (V.printed_length G) (V.lengths G) B σ).mp s
  let I : m.Source := Flat.values .pind m.R ρ
  obtain ⟨w,r⟩ := flat_word (I := I) V.theory e
  have p : I.p=t := b.1 0 (by omega)
  have ca : I.a = V.standard B := b.1 1 (by omega)
  have z : V.present G w.code := by rw [← r,p]; exact y
  rcases le_or_gt n (size w) with l | l
  · exact Or.inl (V.whole_export L q ca r z (d 11) e l)
  obtain ⟨x,k,c⟩ := flat_read (halfRating V.theory) r e
  have eq := FragWord.Word.code_inj (W V.theory).ind
    (k.trans (ca.trans (V.word_standard V.theory B).symm))
  rw [eq] at c
  exact Or.inr ⟨w,c,V.whole_modest L q r z (d 13) e l⟩

end
end Rank.Face

namespace Rank.Print
open SIT SIT.Semantics Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp

/-- An ordinary proof uses only earlier lines, in any initial context. -/
theorem Rating.from_ordinary {m : Engine} {h : m.Upper} {U : Theory}
    (R : Rating h U) (P : List Fm) {w x : Text h}
    (g : (W h).stream.accept R.labels w x) : From R P w x := by
  obtain ⟨s,a⟩ := get_last g
  refine ⟨⟨s,a.line,a.eq,a.atPos⟩,?_⟩
  rintro _ y ⟨t,d,rfl,f⟩
  obtain ⟨p,q⟩ := at_exists w (nn t.start) (d.le.trans d.hi.le)
  have prior (v : Text h) (e : (W h).stream.member p v) : Prior P w (t.stop+1) v := by
    obtain ⟨s,c,r,l⟩ := q.member e
    exact Or.inr ⟨s.stop+1,add_lt_add_right (l.trans_le d.le) _,s,c,rfl,r⟩
  have b := g.1.2 _ _ (d.segment f q (At.whole w) d.hi)
  refine ⟨b.1,?_⟩
  rcases b.2 with v|⟨u,i,j⟩|⟨u,z,n,i,l⟩
  · exact Or.inl v
  · exact Or.inr (Or.inl ⟨u,prior u i,prior _ j⟩)
  exact Or.inr (Or.inr ⟨u,z,n,prior z i,l⟩)

theorem from_nil {m : Engine} [Engine.Wide m] {w x : Warp.T m}
    (h : Warp.proves w x) : From (halfRating (level m)) [] w x :=
  (halfRating (level m)).from_ordinary [] h

end Rank.Print
