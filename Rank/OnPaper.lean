import Rank.Standby

/-!
# Fixed standard words in a polynomial-induction model
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

open Print

abbrev std : Engine := ofSharp (.ofModels (FragBuss.standard_models 0))

theorem std_upper : std.Upper := FragBuss.standard_models 0

theorem stdCode (ts : List Tok) :
    ((W std_upper).R.word ts).code = pack ts := by
  rw [(W std_upper).R.word_code]
  exact FragPositive.emb_eq _ _

theorem std_cast (j : ℕ) : Nat.cast (R := std.X) j = j :=
  (emb std_upper j).symm.trans (FragPositive.emb_eq _ _)

theorem stdSize (ts : List Tok) :
    size ((W std_upper).R.word ts) = ts.length := by
  rw [sw,std_cast]

theorem pack_length (m : Engine) (ts : List Tok) :
    m.R.len (pack ts) = 4*(ts.length:m.X)+1 := by
  have v : FragBuss.standard.len (pack ts) = 4*ts.length+1 := by
    have e := word_len ((W std_upper).R.word ts)
    rw [stdCode,stdSize] at e
    exact e
  have e := Blocks.Ground.length m.basic (Blocks.Ground.canon m.basic) (pack ts)
  rw [v,Face.ground,Face.ground,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at e
  exact e.symm

theorem pack_token (m : Engine) (ts : List Tok) (j : ℕ) (l : j < ts.length) :
    m.lang.token (pack ts) j ts[j] := by
  have t : Natural.token (pack ts) j ts[j] := by
    have u := Face.token_at (At.whole ((W std_upper).R.word ts)) j l
    rw [stdCode,show (Span.mk (L := std.lang) 0 _).start=(0:std.X) from rfl,zero_add,std_cast] at u
    exact u
  have e := absolute m.basic (Scope.token (Scope.standardNum _ (pack ts))
    (Scope.standardNum _ j) ts[j]) (Scope.token (Scope.num _ _) (Scope.num _ _) _)
  rw [← num m (pack ts),← num m j]
  exact e.mpr t

theorem little {u : ℕ} (l : i < (u:m.X)) : ∃ j : ℕ, j < u ∧ (j:m.X)=i := by
  induction u with
  | zero =>
    rw [Nat.cast_zero] at l
    exact (l (nn _)).elim
  | succ u z =>
    rw [Nat.cast_succ,next_iff] at l
    rcases l.eq_or_lt with e|e
    · exact ⟨u,Nat.lt_succ_self _,e.symm⟩
    obtain ⟨j,k,h⟩ := z e
    exact ⟨j,Nat.lt_succ_of_lt k,h⟩

structure OnPaper (p : m.X) (s : m.Pos) (ts : List Tok) : Prop where
  len : s.start+(ts.length:m.X) = s.stop
  digit : ∀ j : ℕ, ∀ b : j < ts.length, m.lang.token p (s.start+j) ts[j]

theorem OnPaper.of_spells {ts : List Tok} (b : s.stop ≤ m.R.len p)
    (f : s.spells p (pack ts)) : OnPaper p s ts := by
  obtain ⟨k,h,t,l⟩ := (spells b).mp f
  rw [pack_length] at t
  have e : k=(ts.length:m.X) := by counting
  subst k
  refine ⟨h,?_⟩
  intro j g
  obtain ⟨d,r,_⟩ := digit_and_slice p (s.start+j)
  have z := pack_token m ts j g
  rw [token] at z ⊢
  have eq := (same_iff r z).mp (l _ (Nat.cast_lt.mpr g))
  rw [← eq]; exact r

theorem waiting (m : Engine) (A : Fm) :
    ∃ (r : m.Page), ∃ i, Waiting r .pind i ∧ r.a=(code A:m.X) := by
  obtain ⟨r,i,t,e⟩ := standard_ticket A
  refine ⟨Blocks.Parser.numbers m.lang r,m.lang.num i,
    ticket_iff.mp ((ticket_absolute m.basic ..).mpr t),?_⟩
  change m.lang.num r.a=_
  rw [e,num]


end
end Rank.Engine

