import Rank.Cross
import Rank.Satisfaction
import Rank.InterpretField
import Rank.FractionOrder
import Rank.OnPaper
import Bridge.Intersection

/-!
# A least ordinary polynomial-induction refutation of nonstandard length
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} 


open SIT.Sharp.Recast (labels)
open SIT.Form (bot)

abbrev wordOf (h : m.Upper) (A : Fm) : Text h := (W h).R.word (word A)
def refutes (w : Text h) := (W h).stream.accept (halfRating h).labels w (wordOf h bot)
def Shortest (w : Text h) := refutes w ∧ ∀ v : Text h, refutes v → size w ≤ size v

theorem witness : ∃ (m : Engine) (_ : Engine.Wide m), ∃ w : Text (level m), refutes w := by
  obtain ⟨z,h,s,u,l⟩ := direct.ambient
    (calibrated.nS (reads .pind) (bounded .pind)) (reads .pind) (bounded .pind)
  let m := ofSharp z
  letI : Engine.Wide m := ⟨z.h,fun x => by obtain ⟨y,t⟩ := s x; exact ⟨y,by change z.O.le x (z.O.len y); rw [t]; exact z.h.discrete.refl _⟩⟩
  exact ⟨m,inferInstance,u,l⟩

theorem shortest [Engine.Wide m] {w : Text h} (e : refutes w) :
    ∃ u : Text h, Shortest u := by
  have test := (halfRating h).submit_word e
  obtain ⟨p,_,r,min⟩ := (elementary_test m .pind _).least test
  obtain ⟨v,a,rfl,g,t⟩ := (pind_exact h _ _).mp r
  have eq := FragWord.Word.code_inj (W h).ind g
  subst a
  refine ⟨v,t,?_⟩
  intro z hz
  have q := le_of_not_gt fun b => min z.code b ((halfRating h).submit_word hz)
  have u := lmono q
  rw [word_len,word_len] at u
  counting

theorem power_cast [Engine.Wide m] (n : ℕ) : twoPow (n:m.X) = ((2^n : ℕ) : m.X) := by
  induction n with
  | zero => rw [Nat.cast_zero,twoPow_zero,pow_zero,Nat.cast_one]
  | succ n g => rw [Nat.cast_succ,twoPow_succ,g,pow_succ',Nat.cast_mul,Nat.cast_ofNat]

theorem unbounded [Engine.Wide m] {w : Text h} (e : refutes w) (n : ℕ) :
    (n:m.X) < size w := by
  intro b
  have u : m.R.len w.code ≤ ((4*n+1 : ℕ) : m.X) := by
    rw [word_len,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left b (nn _)) _
  have q := (le_twoPow ..).mp u
  rw [power_cast] at q
  obtain ⟨k,_,z⟩ := little q
  have c : w.code = (W h).R.emb k := by rw [emb,z]
  obtain ⟨p,A,_,u,d⟩ := (Blocks.Polynomial.accept_iff (W h).R (W h).ind (half_anchor h) k (code bot)).mp
    ⟨_,_,c,(W h).R.word_code _,e⟩
  have eq : A=bot := Words.code_inj u
  subst A
  exact Blocks.consistent ⟨p,d⟩


end
end Rank.Print

