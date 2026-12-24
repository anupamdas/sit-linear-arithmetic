import Rank.Allowance

/-!
# Allow one page of extra space for every future line filler
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


open Sharp.Grammar
def bars (w : T m) := volume .line w

theorem bars_le (x : T m) : bars x ≤ size x :=
  (full_delta (Classical.choice (numbers x)) (At.whole x)).bound

theorem bars_zero (h : legal x) : bars x=0 := by
  let l := Classical.choice (numbers x)
  have e := Marks.same l (nn _) (le_refl (size x)) ((At.whole x).clean.mpr h)
  exact (full_delta l (At.whole x)).unique ((add_zero _).trans e)

theorem bars_cat (u v : T m) : bars (u ⋄ v) = bars u+bars v :=
  (tallies.cat _ u v).trans (Print.add ..)

theorem bars_sep (m : Engine) [Engine.Wide m] : bars (tok m .sep) = 1 :=
  (tallies.one [.sep] (W0 m) .sep).trans (W0 m).h.emb_one

namespace Job
variable (D : Job m)

def fee (u : T m) := size u + D.r*bars u

theorem fee_le (u : T m) : size u ≤ D.fee u := le_self_add

theorem fee_cat (u v : T m) : D.fee (u ⋄ v) = D.fee u+D.fee v := by
  unfold fee; rw [cat,bars_cat,mul_add]; ring

theorem fee_nil : D.fee (nil m) = 0 := by
  rw [fee,se,bars_zero (S0 m).clean_empty,mul_zero,zero_add]

theorem fee_snoc (u : T m) (a : legal x) :
    D.fee ((u ⋄ x) ⋄ tok m .sep) = D.fee u+size x+1+D.r := by
  rw [D.fee_cat,D.fee_cat]
  unfold fee
  rw [st,bars_sep,bars_zero a,mul_one,mul_zero,add_zero,← add_assoc]

theorem fee_single (a : legal x) :
    D.fee (x ⋄ tok m .sep) = size x+1+D.r := by
  have e := D.fee_snoc (nil m) a
  rw [D.fee_nil,zero_add,nil,empty,Sharp.leftId] at e
  exact e
end Job

end
end Rank.Warp

