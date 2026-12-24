import Rank.CheckGoal

/-!
# The literal finite diagonal sentence and its arithmetic test
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ}


open Rank.Print Form

/-- Any uniform implementation of this fixed arithmetic relation. -/
structure Diagonal where
  body : Fm
  wf : body.WF
  denial : ∀ d : Outside, ∀ σ : Val d.D,
    d.M.sat σ body ↔ ¬found (m := outer d) (σ 0) (σ 1)

theorem exists_diagonal : Nonempty Diagonal := by
  have t : Frame.placed 2 dual (fun _ σ => (σ 0,σ 1)) :=
    ⟨⟨0,by decide,fun _ _ => rfl⟩,1,by decide,fun _ _ => rfl⟩
  obtain ⟨A,a,l⟩ := (found_reads t).neg
  exact ⟨⟨A,a,l⟩⟩

namespace Diagonal
variable (D : Diagonal)

def e (D : Diagonal) := code D.body
def pattern (a b : m.X) : Form m.X :=
  all 0 (imp (hole a 0) (all 1 (imp (hole b 1) D.body.embed)))

theorem pattern_wf (a b : m.X) : (D.pattern a b).WF :=
  ⟨trivial,trivial,(Aux.wf_embed _).mpr D.wf⟩

theorem pattern_sat (a b : m.X) (d : Outside) (τ : m.X → Y d) (σ : Val d.D) :
    Aux.sat d.M (pin τ) σ (D.pattern a b) ↔ ¬found (τ a) (τ b) := by
  simp only [pattern,Aux.sat,pin,Aux.sat_embed,D.denial,set_self,set_other (by decide : 0≠1)]
  exact ⟨fun u => u _ rfl _ rfl,by rintro u _ rfl _ rfl; exact u⟩

variable [Engine.Wide m]

def sentence (n : m.X) : T m := write number (D.pattern D.e n)

theorem unfolded (n : m.X) :
    D.sentence n = al (letter m 0) (im (number D.e)
      (al (letter m 1) (im (ptr 1 (number n)) (Warp.std m D.body)))) := by
  change al (letter m 0) (im (write number (hole D.e 0))
    (al (letter m 1) (im (write number (hole n 1))
      (write number D.body.embed)))) = _
  rw [slot,slot,write,subst_embed,ink_std]
  rfl

theorem printed_code (n : m.X) :
    goalCode D.e (number (D.e:m.X)).code (number n).code = (D.sentence n).code := by
  have l := literal m (word D.body)
  have g : (D.e:m.X) = (Warp.std m D.body).code := l
  unfold goalCode
  rw [g,literal,literal,join_code,join_code,join_code,join_code,D.unfolded]
  have ap : ∀ ts us : List Tok, (W0 m).R.word (ts ++ us) =
      (W0 m).R.word ts ⋄ (W0 m).R.word us := Sharp.MatrixScan.append_eq (W0 m)
  have co := Sharp.MatrixScan.cons_eq (W0 m)
  simp only [firstHeader,secondHeader,ap,co .imp [.all],← g,ptr,if_neg (by decide : (1:ℕ)≠0),al,im,Sharp.assoc]

theorem checked_iff (n p : m.X) :
    checked D.e n p ↔ provesAt p (D.sentence n).code := by
  constructor
  · rintro ⟨a,_,t,b,_,u,w⟩
    rwa [spells_exact.mp t,spells_exact.mp u,D.printed_code] at w
  intro w
  exact ⟨_,span_number _,spells_exact.mpr rfl,_,span_number _,spells_exact.mpr rfl,
    by rwa [D.printed_code]⟩

end Diagonal


end
end Rank.Gap.Check

