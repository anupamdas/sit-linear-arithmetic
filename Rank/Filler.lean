import Rank.TranslatedProof

/-!
# Literal K instances for filling the unused page positions
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


open Sharp (hasWords)
open Sharp.Grammar
open Sharp.Recast (logical logic)

abbrev lead (m : Engine) [Engine.Wide m] (d : Tok) :=
  tok m .imp ⋄ refl0 m ⋄ tok m .imp ⋄ tok m d
abbrev closing (m : Engine) [Engine.Wide m] := tok m .v ⋄ refl0 m ⋄ tok m .sep
abbrev filler (j : m.X) := line (im (refl0 m) (im (ze (var j)) (refl0 m)))
abbrev firstLine (i j : m.X) := line (im (refl0 m) (im (eqw (var i) (var j)) (refl0 m)))

theorem k_line (e : Formed x) (g : Formed y) : holds (line (im x (im y x))) := by
  have h := tallies.form_imp e (tallies.form_imp g e)
  exact ((S0 m).accept_ax (lab m) h h.1.1.clean
    (logical ((logic (W0 m)).ax_k hasWords e g))).1

theorem filler_ok (j : m.X) : holds (filler j) :=
  k_line (form_refl m) (tallies.form_zero (is_var j))

theorem first_ok (i j : m.X) : holds (firstLine i j) :=
  k_line (form_refl m) (tallies.form_eq (is_var i) (is_var j))

theorem lead_size (m : Engine) [Engine.Wide m] (d : Tok) : size (lead m d) = 6 := by
  unfold lead
  rw [cat,st,cat,size_refl,cat,st,st]; norm_num

theorem closing_size (m : Engine) [Engine.Wide m] : size (closing m) = 5 := by
  unfold closing
  rw [cat,st,cat,size_refl,st]; norm_num

theorem split_filler (j : m.X) : filler j = lead m .zero ⋄ ticks j ⋄ closing m := by
  simp only [filler,line,im,ze,var,lead,closing,Sharp.assoc]

theorem split_first (i j : m.X) :
    firstLine i j = (lead m .eq ⋄ var i) ⋄ ticks j ⋄ closing m := by
  simp only [firstLine,line,im,eqw,var,lead,closing,Sharp.assoc]

theorem filler_len (j : m.X) : size (filler j) = j+11 := by
  rw [split_filler,cat,lead_size,cat,ticks_size,closing_size]; ring

theorem ticks_band (s : Near r k j) : Band r k (ticks j) := by
  refine ⟨by rw [ticks_size]; exact s,?_⟩
  intro i l q
  rw [ticks_size] at l
  exact (q (ticks_token l)).elim

theorem filler_band (s : Near r k j) : Band r (k+11) (filler j) := by
  rw [split_filler]
  exact ((Band.length _ (lead_size m .zero).le).join ((ticks_band s).join
    (Band.length _ (closing_size m).le))).weaken (by counting)


end
end Rank.Warp

