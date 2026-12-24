import Rank.LedgerAx
/-! # Name and sharp guard tests on entries of the finite table -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {Γ : Frame}


open ModelSchema (Expr)
open ModelSchema.Expr
open Sharp.Syntax.GuardTests
open FragLengthGraph (lengthF)
variable {L : MarksOn m} {R : ∀ m : Engine, Γ.Args m → MarksOn m}
  {f g a b : Expression Γ}

def spellsVar (x : m.X) :=
  ∃ i, i ≤ m.R.len x ∧ 4*i ≤ m.R.len x ∧
    concatenate (maxLow x (4*i)+1) (pack [.v]) = x

theorem varCode [Engine.Wide m] (i : m.X) :
    concatenate (twoPow (4*i)) (pack [.v]) = (var i).code := by
  have e : (ticks i).code = twoPow (4*i) := by
    obtain ⟨w,h,_⟩ := from_code (level m) (twoPow_len (4*i))
    exact read_text ⟨w,h⟩
  rw [← e,literal,join_code]; rfl

theorem varExact [Engine.Wide m] (x : m.X) :
    spellsVar x ↔ ∃ w : T m, x = w.code ∧ w.isName := by
  constructor
  · rintro ⟨i,_,h,e⟩
    rw [maxLow_base h] at e
    exact ⟨_,e.symm.trans (varCode i),is_var i⟩
  rintro ⟨w,rfl,n⟩
  obtain ⟨i,rfl⟩ := var_index n
  have t := word_len (var i)
  rw [var_size] at t
  have z : 4*i ≤ m.R.len (var i).code := by counting
  exact ⟨i,by counting [nn i],z,by rw [maxLow_base z]; exact varCode i⟩

theorem varSigned (x : Value Γ f) : Signed Γ (fun m u => spellsVar (f m u)) := by
  unfold spellsVar
  apply x.len.existsSigned
  have h := (numeral (Γ.pair .index) 4).toValue.mul Range.last.toValue
  let v := x.pull .index
  exact (h.le v.len.toValue).and
    ((((v.maxLow h).add (Range.one _).toValue).concatenate
      (numeral _ (pack [.v])).toValue).eq v)

def positions (x a b : m.X) : ℕ → m.X
  | 0 => x
  | 1 => a
  | _ => b

def unaryDiagrams (L : Fm) : List Expr :=
  [eqC (arg 1) (arg 0),succC (arg 1) (arg 0),half,
   Sharp.Syntax.GuardTests.size L (arg 1) (arg 0),sharp L]

def binaryDiagrams (L : Fm) : List Expr :=
  [addC (arg 1) (arg 2) (arg 0),mulC (arg 1) (arg 2) (arg 0),shift L]

def activeCode (L : MarksOn m) (x : m.X) :=
  L 1 x ∧ ∀ i ∈ [1,2,3,4], x ≠ (pack (varWord i) : m.X)

def recognized (x a b g : m.X) (l : List Expr) :=
  ∃ e ∈ l, g = assemble (positions x a b) e

def sharpCode (L : MarksOn m) (x g : m.X) :=
  activeCode L x ∧ (recognized x x x g [zeroC (arg 0)] ∨
    ∃ a, L 0 a ∧ (activeCode L a ∧ a ≠ x) ∧
      (recognized x a a g (unaryDiagrams lengthF) ∨ ∃ b, L 0 b ∧
        (activeCode L b ∧ b ≠ x) ∧ recognized x a b g (binaryDiagrams lengthF)))

theorem recogSigned (x : Value Γ f) (y : Value Γ a) (z : Value Γ b) (v : Value Γ g)
    (l : List Expr) :
    Signed Γ (fun m u => recognized (f m u) (a m u) (b m u) (g m u) l) := by
  apply Signed.someOf (V := fun e m u => g m u = assemble (positions (f m u) (a m u) (b m u)) e)
  intro e _
  apply v.eq
  apply assembled (ρ := fun m u => positions (f m u) (a m u) (b m u))
  rintro (_|_|_)
  · exact x
  · exact y
  exact z

theorem activeSigned (t : Packet Γ R) (x : Value Γ f) :
    Signed Γ (fun m u => activeCode (R m u) (f m u)) :=
  ((t (here Γ)).read 1 x).and
    (Signed.every (R := fun i m u => f m u ≠ (pack (varWord i) : m.X)) _
      (fun i _ => x.ne (numeral _ (pack (varWord i))).toValue))

theorem sharpSigned (t : Packet Γ R) (x : Value Γ f) (v : Value Γ g) :
    Signed Γ (fun m u => sharpCode (R m u) (f m u) (g m u)) := by
  unfold sharpCode
  apply (activeSigned t x).and
  apply (recogSigned x x x v _).or
  apply t.ex
  intro Δ p r a y
  have x' := x.atSlots r
  have v' := v.atSlots r
  apply ((activeSigned (t.shift r) y).and (y.ne x')).and
  apply (recogSigned x' y y v' _).or
  apply Packet.ex (t.shift r)
  intro Ξ q u b z
  exact ((activeSigned (t.shift (r.comp u)) z).and (z.ne (x'.atSlots u))).and
    (recogSigned (x'.atSlots u) (y.atSlots u) z (v'.atSlots u) _)

end
end Rank.Gap.Check

