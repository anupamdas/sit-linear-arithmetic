import Rank.Staged

/-!
# A common initial piece and a literal last occurrence of the requested conclusion
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok} {J : Sheet m} {H : m.X} {K : ℕ}


def opener (H : m.X) := lead m .eq ⋄ var (cutSub H 7)

theorem opener_size (a : Large H) : size (opener H) = H := by
  have e := cutSub_of_le (show 7 ≤ H by simpa using (a 7).le)
  rw [opener,cat,lead_size,var_size]
  counting

theorem opener_legal (H : m.X) : Legal (opener H) :=
  ((Legal.tag .imp).cat ((legal_form (form_refl _)).cat
    ((Legal.tag .imp).cat (.tag .eq)))).cat (.name (is_var _))

open Classical in
def firstDigit (H i : m.X) : Tok :=
  if h : i < size (opener H) then (opener_legal H i h).choose else .tick

theorem first_spec (a : Large H) (l : i < H) :
    m.lang.token (opener H).code i (firstDigit H i) := by
  have t := l.trans_eq (opener_size a).symm
  rw [firstDigit,dif_pos t]
  exact (opener_legal H i t).choose_spec

theorem first_v (a : Large H) (l : i+1=H) : m.lang.token (opener H).code i .v := by
  let b := lead m .eq
  let j := cutSub H 7
  have u : size b + j=i := by
    have e := opener_size a
    change size (b ⋄ var j) = H at e
    rw [cat,var_size] at e
    counting
  rw [← u]
  exact (after (show j < size (var j) by rw [var_size]; exact lt_add_one _) b .v).mpr
    (var_term j)

def core (u : T m) := closing m ⋄ u ⋄ lead m .zero
def ending (x : T m) := closing m ⋄ line x
def stack (H i j : m.X) (u x : T m) :=
  opener H ⋄ ticks i ⋄ core u ⋄ ticks j ⋄ ending x

theorem core_size (u : T m) : size (core u) = size u+11 := by
  rw [core,cat,closing_size,cat,lead_size]; ring

theorem core_band (a : Band r k u) : Band r (k+11) (core u) :=
  ((Band.length _ (closing_size m).le).join
    (a.join (Band.length _ (lead_size m .zero).le))).weaken (by counting)

theorem ending_size (x : T m) : size (ending x) = size x+6 := by
  rw [ending,cat,closing_size,line_len]; ring

theorem stack_proves (H i j : m.X) (a : holds u) (b : (S0 m).ok (lab m) u x) :
    proves (stack H i j u x) x := by
  let t := firstLine (cutSub H 7) i
  have d := first_ok (cutSub H 7) i
  have g := join_holds (join_holds d a) (filler_ok j)
  have l : Includes u ((t ⋄ u) ⋄ filler j) :=
    fun _ e => (S0 m).member_left ((S0 m).member_right d.1 e)
  have f : Formed x := b.1
  have e : stack H i j u x = snoc ((t ⋄ u) ⋄ filler j) x := by
    unfold stack core ending opener line snoc t
    rw [split_first,split_filler]
    simp only [Sharp.assoc]
  rw [e]
  exact (S0 m).accept_snoc _ g f.1.1.clean (l.ok b)


end
end Rank.Warp

