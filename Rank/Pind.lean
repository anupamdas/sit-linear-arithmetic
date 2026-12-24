import Rank.Zero
import Blocks.PindQuery
import Blocks.Interface

/-!
# Polynomial induction and the actual standard checker
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} 


open Blocks (S Calibrated raw)
open FragBuss (standard_models)
open FragPositive (emb_eq)

abbrev halfRating (h : m.Upper) := zeroRating (U := .pind) h rfl

theorem half_anchor (h : m.Upper) :
    Blocks.Polynomial.Anchors (W h).R (halfRating h).labels := by
  have ok := Sharp.Syntax.correct (W h)
  refine ⟨ok.form,?_,ok.name,rfl,rfl⟩
  intro w n eq
  exact (Sharp.Matcher.run_standard ok eq (σ := fun _ => pack [])
    (ρ := fun _ => empty h) (fun _ => (W h).R.word_code []) (queries .pind)).trans
    (ordinary_iff _ _)

theorem half_raw (h : m.Upper) (p a : ℕ) :
    m.R.sat (Blocks.pair ((W h).R.emb p) ((W h).R.emb a)) (functional .pind) ↔
    raw p a = true := by
  rw [pind_exact h,Blocks.raw_iff]
  apply (Blocks.Polynomial.accept_iff (W h).R (W h).ind (half_anchor h) p a).trans
  constructor
  · rintro ⟨l,A,rfl,rfl,q⟩
    exact ⟨_,_,rfl,rfl,Blocks.checks_iff.mpr ⟨l,rfl,q⟩⟩
  · rintro ⟨l,A,rfl,rfl,q⟩
    obtain ⟨s,rfl,r⟩ := Blocks.checks_iff.mp q
    exact ⟨s,A,rfl,rfl,r⟩

theorem calibrated : Calibrated (functional .pind) S := by
  apply Blocks.calibrated_S.mpr
  intro p a
  have t := half_raw (m := ofSharp (.ofModels (standard_models 0))) (standard_models 0) p a
  change FragBuss.standard.sat (Blocks.pair ((standard_models 0).ring.emb p)
      ((standard_models 0).ring.emb a)) (functional .pind) ↔ _ at t
  rwa [emb_eq,emb_eq] at t

theorem correct : Blocks.Correct (box .pind) := calibrated.correct (reads .pind)

theorem d1 {A : Fm} (p : Blocks.Proves S A) : Blocks.Proves S (box .pind A) :=
  (reads .pind).reflect (bounded .pind) (fun σ => (correct _ σ).mpr p)

theorem true_con : Blocks.truth (consistency .pind) := correct.con


end
end Rank.Print

