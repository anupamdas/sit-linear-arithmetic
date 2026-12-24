import Rank.WholeAdmit
import Rank.Shortest
import Rank.Coordinates

/-!
# Every accepted proof of length at least the threshold exports a prescribed word
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {J : Sheet m} {T T' : Trail A} {B C : Fm} {l o : m.X} {δ : Tok} {D : ℕ} {U : Theory} {c : Channel} {R : Rating h U} {I : m.Source} {f : ℕ → m.X}


theorem whole_export (L : Atlas G P) (q : Threshold G (V.val n) (V.val (m.R.len n)))
    {B : Fm} (b : I.a=V.standard B) (p : I.p=w.code)
    (z : V.present G w.code) (t : V.present G (I.table .line))
    (v : I.flat .pind) (a : n ≤ size w) : B ∈ P := by
  obtain ⟨_,_,last,_,r,rfl,g,j,k,_⟩ := (flat_iff p).mp v
  obtain ⟨s,y,c,_,x,d,bx⟩ := (final_iff p).mp last
  have e := Whole.top g j
  have kp := V.lift_fields k c (y.trans e.symm) d
  have large := V.ve.mpr (a.trans j.ge)
  have fit := z.length.mono (V.ve.mpr (j.le.trans (width_le w)))
  obtain ⟨l,h,v',_,_,_,dim,_,_,u⟩ := kp.fields
  obtain ⟨T,_,_,rfl,f,r'⟩ := u (dim.deep q large L.huge)
  obtain ⟨_,B',u,r⟩ := Face.long_export L (dim.long q large fit) t f r'
  have eq : x = (W _).R.word (word B) :=
    FragWord.Word.code_inj (W _).ind (bx.trans (b.trans (V.word_standard _ B).symm))
  rw [eq,V.word_nat] at r
  have h' : B=B' := Words.code_inj (Nat.cast_injective r)
  exact h'.symm ▸ u

theorem flat_necessary (L : Atlas G P) (q : Threshold G (V.val n) (V.val (m.R.len n)))
    {B : Fm} {σ : Val (V.domain G).El}
    (s : (V.domain G).ops.graphs.sat σ (Flat.box .pind B))
    (bound : ∀ w : Text (m := m) V.theory,
      (W V.theory).stream.accept (halfRating V.theory).labels w (wordOf V.theory B) → n ≤ size w) :
    B ∈ P := by
  obtain ⟨t,ρ,y,d,b,e⟩ := (Flat.box_in_domain .pind (V.domain G) V.theory.toBasic
    (V.printed_length G) (V.lengths G) B σ).mp s
  let I : m.Source := Flat.values .pind m.R ρ
  obtain ⟨w,r⟩ := flat_word (I := I) V.theory e
  have p : I.p=t := b.1 0 (by omega)
  have ca : I.a = V.standard B := b.1 1 (by omega)
  obtain ⟨x,k,c⟩ := flat_read (halfRating V.theory) r e
  have eq := FragWord.Word.code_inj (W V.theory).ind
    (k.trans (ca.trans (V.word_standard V.theory B).symm))
  rw [eq] at c
  exact V.whole_export L q ca r (by rw [← r,p]; exact y) (d 11) e (bound w c)


end
end Rank.Face

