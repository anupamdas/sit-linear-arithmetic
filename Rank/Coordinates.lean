import Rank.Geography

/-!
# The aligned length exists with polynomial slack and a freely chosen header
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {J : Sheet m} {T T' : Trail A} {B C : Fm} {l o : m.X} {δ : Tok} {D : ℕ} {U : Theory} {c : Channel} {R : Rating h U} {I : m.Source} {f : ℕ → m.X}


theorem coordinates (u : Unlimited (V.val n)) (a : ℕ)
    (depth : ℕ) (dp : 0 < depth) (first : m.X → m.X → Tok) :
    ∃ J, V.Sized J n a ∧ J.depth=depth ∧ J.first = first J.part := by
  obtain ⟨l,i,b,c,y,h,eq,sm,large⟩ := V.choose_width u a
  obtain ⟨g,r⟩ := roof_exists (V.all_small (l+3)) h.pos
  have gp : 0 < g := by counting [r.2.1]
  obtain ⟨v,e⟩ := edge_exists (V.all_small (m.R.half l))
  obtain ⟨p,q⟩ := roof_exists (V.all_small (v+1)) gp
  obtain ⟨pp,ip,pl⟩ := page_room h r e q b
  obtain ⟨k,d⟩ := pred (show 0 < l by counting)
  obtain ⟨z,o⟩ := edge_exists (V.all_small k)
  obtain ⟨t,f⟩ := roof_exists (V.all_small (z+1)) pp
  obtain ⟨len,sz,big,room⟩ := fill_length pp ip pl b d o f
  let J : Sheet m := ⟨t+i,i,g,p,depth,first i⟩
  have z' : J.logsize = l := len
  have ready : J.Ready :=
    ⟨big,z'.symm ▸ h,by rw [z']; exact r,by rw [z']; exact ⟨v,e,q⟩,
      ⟨_,f.1,rfl⟩,dp,sz⟩
  have land : V.Landscape J := ⟨ready,by rw [z']; exact large, by rw [z']; exact eq⟩
  refine ⟨J,⟨land,?_,add_lt_add_right (room _ y) i,ip⟩,rfl,rfl⟩
  intro P
  refine ⟨V.lift_length (V.vpos.mp u.pos),?_,?_⟩
  · change Modest _ (V.val J.logsize)
    rw [z']; exact sm
  change _ ≤ V.val J.logsize
  have e' := V.ve.mpr c
  rw [V.times,V.num] at e'
  rw [z']
  exact e'

theorem Sized.ambient {V : Face A m.R} (s : V.Sized J n D)
    (gap : V.NoShort P F (V.val (m.R.len n)))
    (issued : ∀ a ∈ P, ∃ w : Text (m := m) V.theory, J.Issued a w) :
    V.Ambient P F n J := ⟨s.setting,s.zone P,gap,issued⟩


end
end Rank.Face

