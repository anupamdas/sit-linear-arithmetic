import Rank.Submit

/-!
# All-input equivalence to the ordinary Hilbert checks
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U} {L : Marks w} {I : m.Source}


theorem Rating.submit_word (R : Rating h U) (f : (W h).stream.accept R.labels w x) :
    m.R.sat (Blocks.pair w.code x.code) (functional U) := by
  obtain ⟨s,b⟩ := get_last f
  obtain ⟨mask,z,marked⟩ := b.mask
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
  obtain ⟨m',a,t⟩ := assigned (I := I) mask D P assigned'
  let q := reload r I.a I.tapes
  have g : q.toInput=I := by
    change Input.mk w.code I.a I.tapes = I
    rw [← hp]
    rfl
  have k : D.loaded q.toInput := g.symm ▸ a
  have blk : Block w q :=
    ⟨sr.reload_ok I.a I.tapes,rfl,cl,p I.a I.tapes k⟩
  rw [functional_iff]
  refine ⟨σ,u,submit good b hp ha (limits (by rw [m']; exact z) D P d a t)
    ?_ q g blk rfl top P t⟩
  intro i l
  rw [Input.marks,m',bitL]
  exact marked i l

theorem Rating.exact (R : Rating h U) (p a : m.X) :
    m.R.sat (Blocks.pair p a) (functional U) ↔ R.accepts p a := by
  refine ⟨R.read,?_⟩
  rintro ⟨w,x,rfl,rfl,d⟩
  exact R.submit_word d

/-- Exact agreement on all inputs, not just numerals. The right side
is the same unshared stream test used in the earlier zero-level proof. -/
theorem zero_exact (h : m.Upper) (p a : m.X) :
    m.R.sat (Blocks.pair p a) (functional (.ind 0)) ↔ Sharp.Syntax.proof (W h) p a :=
  (zeroRating (U := .ind 0) h rfl).exact p a

theorem pind_exact (h : m.Upper) (p a : m.X) :
    m.R.sat (Blocks.pair p a) (functional .pind) ↔
      (zeroRating (U := .pind) h rfl).accepts p a :=
  (zeroRating (U := .pind) h rfl).exact p a


end
end Rank.Print

