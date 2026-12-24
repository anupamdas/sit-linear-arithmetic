import Rank.Waiting

/-!
# One standard formula printed as a single parsed block
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U} {L : Marks w} {I : m.Source}


open Sharp.Grammar

theorem one_line (t : Formed x) :
    LastLine (x ⋄ sep h) x ⟨0,size x⟩ := by
  let w := x ⋄ sep h
  obtain ⟨i,_,_,l,r⟩ := (At.whole w).split
  have e : 0+size x=i := l.end_eq
  rw [zero_add] at e
  subst i
  have f : size x + size (sep h) = size w := r.end_eq
  rw [show size (sep h) = 1 from st ..] at f
  have y := (lt_add_one _).trans_eq f
  exact ⟨f,⟨nn _,y,.inl rfl,(At.one w y .sep).mpr (by rw [f]; exact r),
    l.clean.mpr t.1.1.clean⟩,l,t⟩

theorem standby (R : Rating h U) (t : Formed x) :
    ∃ r : m.Page, Waiting r U (size x) ∧ r.a=x.code := by
  let w := x ⋄ sep h
  have b := one_line t
  obtain ⟨mask,z,marked⟩ := b.mask
  obtain ⟨P⟩ := R.ideal w
  let source : m.Source := ⟨w.code,x.code,fun _ => 0⟩
  have eq : 4*(0+size w)+1 ≤ m.R.len source.p := by
    rw [zero_add]; exact (word_len w).ge
  obtain ⟨j,y,v,e⟩ := setup_exists source b.large eq
  let r : m.Page := ⟨source,0,size w,j,y,v⟩
  have sr : Setup r := e
  have top : r.top=size w := zero_add _
  have clean : Legal w := (legal_form t).cat (Legal.tag _)
  have cl : Engine.Clean r := clean.interval rfl top.le
  obtain ⟨D,d,p⟩ := sr.directory cl h
  rw [top] at d
  let q := reload r x.code (load mask D P)
  have l : q.top=size w := top
  have m' : q.mask=mask := rfl
  obtain ⟨_,a,o⟩ := assigned (U := U) (I := q.toInput) mask D P (fun _ _ => rfl)
  have g : Block w q := ⟨sr.reload_ok _ _,rfl,cl,p _ _ a⟩
  have u := limits (I := q.toInput) (by rw [m']; exact z) D P d a o
  have b' : size x+1=q.top := b.eq.trans l.symm
  have y : size x < q.top := (lt_add_one _).trans_eq b'
  obtain ⟨M⟩ := numbers w
  refine ⟨q,⟨⟨word_len _,b.large,Engine.limits.mp u,?_⟩,rfl,b.eq.symm,g.setup,g.good,
    marked,?_,(b.atPos.spells _).mpr rfl,P.valid g b.atPos ⟨le_rfl,y.le⟩ t o,?_⟩,rfl⟩
  · exact fun i d => (token_exists h _ _).mpr (clean _ d)
  · exact (numbered (s := ⟨0,size x⟩) g M le_rfl y 0).mpr
      ⟨⟨b.line,b.live⟩,by rw [← b']; exact M.self _⟩
  exact (P.off_head g b.line.hi (b.line.ends.noHead b.line.hi g 0)).mp (P.agrees_all o _)

theorem standard_ticket (A : Fm) :
    ∃ (r : Region Natural) (i : ℕ), ticket .pind r i ∧ r.a=code A := by
  let M := Engine.ofSharp (.ofModels (FragBuss.standard_models 0))
  have g : M.Upper := FragBuss.standard_models 0
  have f : Formed ((W g).R.word (word A)) := tallies.form_word A
  obtain ⟨r,i,v⟩ := standby (halfRating g) f
  refine ⟨r,_,ticket_iff.mpr i,?_⟩
  rw [v,(W g).R.word_code]
  exact FragPositive.emb_eq _ _


end
end Rank.Print

