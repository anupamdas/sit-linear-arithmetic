import Rank.WholeRead

/-!
# Eliminating the mask variable and proving all-input equivalence
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {R : Rating h U} {I : m.Source}


def dropMask {A : Type} (σ : Val A) : Val A := fun j => if j < 2 then σ j else σ (j+1)

theorem noMask {σ : Val m.X} (t : (onValues U m.R σ).mask = (0:m.X)) :
    Flat.values U m.R (dropMask σ) = onValues U m.R σ := by
  have z : 0 < U.count := by simp [Theory.count]
  change (onValues U m.R σ).tapes 0 = (0:m.X) at t
  simp only [onValues,if_pos z] at t
  have eq : (Flat.values U m.R (dropMask σ)).tapes = (onValues U m.R σ).tapes := by
    funext i
    rcases i with _|i
    · simp only [Flat.values,onValues,Nat.lt_irrefl,false_and,if_false,if_pos z]
      exact t.symm
    simp [Flat.values,onValues,dropMask,show ¬i+1+1<2 by omega]
  exact congrArg (Input.mk (L := m.lang) (σ 0) (σ 1)) eq

theorem shrinkVars {σ : Val m.X} {p a : m.X}
    (u : Blocks.Varies m.R (Blocks.pair p a) σ U.count) :
    Blocks.Varies m.R (Blocks.pair p a) (dropMask σ) (Flat.count U) := by
  unfold Flat.count
  constructor
  · intro i e
    rw [dropMask]
    split
    · exact u.1 _ (by omega)
    · rw [u.1 _ (by omega)]
      simp [Blocks.pair,show i ≠ 0 by omega]
  intro i e b
  rw [dropMask,if_neg (by omega : ¬i < 2)]
  exact u.2 _ (by omega) (by omega)

theorem collapse {σ : Val m.X} {p a : m.X}
    (u : Blocks.Varies m.R (Blocks.pair p a) σ U.count)
    (t : (onValues U m.R σ).mask = (0:m.X)) (d : (onValues U m.R σ).flat U) :
    ∃ τ, Flat.Accepts U m.R p a τ :=
  ⟨_,shrinkVars u,by rw [noMask t]; exact d⟩

theorem Rating.put_flat (R : Rating h U) (f : (W h).stream.accept R.labels w x) :
    m.R.sat (Blocks.pair w.code x.code) (Flat.functional U) := by
  obtain ⟨s,b⟩ := get_last f
  have z : m.R.len 0 ≤ size w := by rw [lzero]; exact nn _
  obtain ⟨P⟩ := R.ideal w
  let source : m.Source := ⟨w.code,x.code,fun _ => 0⟩
  have eq : 4*(0+size w)+1 ≤ m.R.len source.p := by
    rw [zero_add]
    exact (word_len w).ge
  obtain ⟨j,y,v,e⟩ := setup_exists source b.large eq
  let r : m.Page := ⟨source,0,size w,j,y,v⟩
  have sr : Setup r := e
  have top : r.top=size w := zero_add _
  have good : Good R w := f.1
  have clean := good.legal b.eq b.line.ends
  have cl : Engine.Clean r := clean.interval rfl top.le
  obtain ⟨D,d,p⟩ := sr.directory cl h
  rw [top] at d
  obtain ⟨σ,u,assigned'⟩ := make_assignment w x.code D P z d
  let I : m.Source := onValues U m.R σ
  have hp : I.p=w.code := u.1 0 (by omega)
  have ha : I.a=x.code := u.1 1 (by omega)
  obtain ⟨m',a,t⟩ := assigned (I := I) 0 D P assigned'
  let q := reload r I.a I.tapes
  have g : q.toInput=I := by
    change Input.mk w.code I.a I.tapes = I
    rw [← hp]
    rfl
  have k : D.loaded q.toInput := g.symm ▸ a
  have blk : Block w q :=
    ⟨sr.reload_ok I.a I.tapes,rfl,cl,p I.a I.tapes k⟩
  rw [Flat.functional_iff]
  refine collapse (U := U) u m' ?_
  exact whole_submit good b hp ha (limits (by rw [m']; exact z) D P d a t)
    q g blk rfl top P t
 
theorem Rating.flat_exact (R : Rating h U) (p a : m.X) :
    m.R.sat (Blocks.pair p a) (Flat.functional U) ↔ R.accepts p a := by
  refine ⟨R.flat_read,?_⟩
  rintro ⟨w,x,rfl,rfl,d⟩
  exact R.put_flat d



end
end Rank.Print

