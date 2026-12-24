import Rank.WinCut

/-!
Attach a fixed unary condition before choosing the diagonal search limit.
If there is no success at a given finite depth, the resulting implication
has a proof with only logarithmic allowance. Its antecedent is used once.
-/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} [Engine.Wide m] {x y z n : m.X}

open Rank.Print Form


def demand (A : Fm) (x : m.X) : Form m.X :=
  all 5 (imp (hole x 5) A.embed)

omit [Engine.Wide m] in
theorem demand_wf {A : Fm} (a : A.WF) (x : m.X) : (demand A x).WF :=
  ⟨trivial,(Aux.wf_embed _).mpr a⟩

omit [Engine.Wide m] in
theorem demand_sat {U : UnaryTest} {A : Fm}
    (a : ∀ (d : Outside) (σ : Val d.D), d.M.sat σ A ↔ U d (σ 5))
    (x : m.X) (d : Outside) (τ : m.X → Y d) (σ : Val d.D) :
    Aux.sat d.M (pin τ) σ (demand A x) ↔ U d (τ x) := by
  simp only [demand,Aux.sat,pin,Aux.sat_embed,a,set_self]
  exact ⟨fun h => h _ rfl,by rintro h _ rfl; exact h⟩

theorem demand_print (A : Fm) (f : Fits s x) :
    write (label s) (demand A x) = write number (demand A x) := by
  change al (letter m 5) (im (write (label s) (hole x 5)) (write (label s) A.embed)) =
    al (letter m 5) (im (write number (hole x 5)) (write number A.embed))
  rw [slot,slot,label_eq f,write,write,subst_embed,ink_std,ink_std]

theorem demand_brief {U : UnaryTest} {A : Fm} (a : A.WF)
    (b : ∀ (d : Outside) (σ : Val d.D), d.M.sat σ A ↔ U d (σ 5))
    (h : Large s) (q : Can s (fun d τ => U d (τ s))) :
    Brief s (write number (demand A s)) := by
  rw [← demand_print A (tiny_scale h).fits]
  exact q.use h (demand_wf a s) (fun d τ σ => (demand_sat b s d τ σ).mpr)

theorem deny {U : UnaryTest} {A : Fm} (D : Diagonal) (a : A.WF)
    (b : ∀ (d : Outside) (σ : Val d.D), d.M.sat σ A ↔ U d (σ 5))
    (h : Large s) (i k : ℕ)
    (bad : ¬∃ (d : Outside) (x : Y d), challenge D U k i d x) :
    Brief (m.R.len s) (im (write number (demand A s)) (D.sentence (s*(k:m.X)))) := by
  have t := win_len h
  have f : Fits (m.R.len s) s :=
    Tiny.fits (show Tiny (m.R.len s) s from ⟨1,by rw [Nat.cast_one,mul_one]⟩)
  have p := f.mul (tiny_nat t k).fits
  have g := ((stage_accept i h).join t ((Can.nat t i).join t (Can.lt t f (h i)))).join t
    ((Can.nat t D.e).join t ((Can.nat t k).join t (Can.mul t f (tiny_nat t k).fits)))
  rw [← demand_print A f,← D.marked p t]
  apply g.use t (A := imp (demand A s) (D.pattern D.e (s*(k:m.X))))
    ⟨demand_wf a _,D.pattern_wf ..⟩
  rintro d τ σ ⟨⟨cut,num,gt⟩,ee,kk,mul⟩ u
  apply (D.pattern_sat ..).mpr
  rw [mul,kk,ee]
  rw [num] at gt
  exact fun found => bad ⟨d,τ s,gt,cut,(demand_sat b s d τ σ).mp u,found⟩

theorem finite_challenges {U : UnaryTest} (D : Diagonal)
    (a : FormulaFor (fun d σ => U d (σ 5))) (h : Large s)
    (con : ∀ w : T m, ¬refutes w) (g : Can s (fun d τ => U d (τ s))) :
    ∃ k : ℕ, ∀ i : ℕ, ∃ d : Outside, ∃ x : Y d, challenge D U (k+2) i d x := by
  obtain ⟨A,u,b⟩ := a
  obtain ⟨k,c⟩ := (demand_brief u b h g).budget
  refine ⟨k,fun i => ?_⟩
  by_contra v
  have e := deny D u b h i (k+2) v
  have w := write_form (fun i : m.X => number_form i) (D.pattern D.e (s*((k+2:ℕ):m.X)))
  have r := (D.reaches _).mpr (win_budget h c e w)
  obtain ⟨z,_,p⟩ := D.refute (win_scale h (k+1)) r
  exact con z p

end
end Rank.Gap.Check
