import Rank.CheckDiagonal

/-!
# Turning a successful short-proof search into a short ordinary refutation
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} [Engine.Wide m] {x y z n i j w u v : m.X}


open Rank.Print Form

namespace Diagonal
variable (D : Diagonal)

theorem marked (u : Fits s n) (h : Large s) :
    write (label s) (D.pattern D.e n) = D.sentence n := by
  change al (letter m 0) (im (write (label s) (hole D.e 0))
    (al (letter m 1) (im (write (label s) (hole n 1))
      (write (label s) D.body.embed)))) = _
  rw [slot,slot,label_eq u,label_eq (tiny_nat h D.e).fits,write,subst_embed,ink_std,D.unfolded]
  rfl

theorem reaches (n : m.X) :
    found D.e n ↔ ∃ w, m.R.len (m.R.len w.code) ≤ n ∧ proves w (D.sentence n) := by
  unfold found
  simp only [D.checked_iff]
  constructor
  · rintro ⟨p,h,t⟩
    obtain ⟨w,y,rfl,e,g⟩ := (pind_exact (level m) ..).mp t
    rw [eqcode.mpr e] at g
    exact ⟨w,h,g⟩
  rintro ⟨w,h,g⟩
  exact ⟨_,h,(halfRating (level m)).submit_word g⟩

theorem short (r : found D.e n) : Brief n (D.sentence n) := by
  obtain ⟨w,g,t⟩ := (D.reaches n).mp r
  refine ⟨w,⟨1,?_⟩,t⟩
  rw [Nat.cast_one,mul_one]
  exact (lmono (width_le _)).trans g

theorem refute (h : Large n) (r : found D.e n) :
    ∃ w : T m, Tiny n (size w) ∧ refutes w := by
  have q : Told n (label n) (D.pattern D.e n) := by
    unfold Told
    rw [D.marked (tiny_scale h).fits h]
    exact D.short r
  have a : Can n (fun _ τ => ¬found (τ D.e) (τ n)) :=
    Can.make (D.pattern_wf ..) q fun _ _ _ => (D.pattern_sat ..).mp
  exact Can.literal (a := bot) h (a.join h (found_accept h (tiny_nat h D.e) r))
    (show bot.WF from trivial) (fun _ _ v => (v.1 v.2).elim)

end Diagonal


end
end Rank.Gap.Check

