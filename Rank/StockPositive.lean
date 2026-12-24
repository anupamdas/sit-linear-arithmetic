import Rank.StockSigned

/-!
The large witness gives a length budget. Each seed then carries a pair
of tapes of bounded width. The only other quantifiers are index loops.
-/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {Γ : Frame} {s : m.X}

open Rank.Print Form

variable {n w z q s' b t f g : Expression Γ}


theorem Range.roomBound (a : Range Γ b) :
    Range Γ (fun m x => Check.room (b m x)) :=
  let v := a.mul a
  (v.mul v).mul (v.mul v)

theorem Range.stored (a : Range Γ n) (r : Range Γ w) :
    Range Γ (fun m x => Check.storage (n m x) (w m x)) :=
  ((a.add a).add (Range.number Γ 0)).mul r

theorem packedPositive {P : Signal} (p : Certified P) (a : Range Γ n) (r : Range Γ w)
    (u : Range Γ s') (e : Value Γ f) (v : Range Γ b) (d : Value Γ t) :
    Positive Γ (fun m x =>
      ∃ z, m.R.len z ≤ storage (n m x) (w m x) ∧
      ∃ q, m.R.len q ≤ storage (n m x) (w m x) ∧
        P m (has (n m x) (w m x) q) ∧
        contents (n m x) (w m x) z q (s' m x) (f m x) (b m x) (lowPower (t m x))) := by
  apply (a.stored r).storage
  apply ((a.stored r).pull .tape).storage
  let l := (a.pull .tape).pull .tape
  let j := (r.toValue.pull .tape).pull .tape
  apply Signed.pro
  apply (p (packet l j Value.last)).and
  exact contentsSigned l j (Value.last.pull .tape) Value.last ((u.pull .tape).pull .tape)
    ((e.pull .tape).pull .tape) ((v.pull .tape).pull .tape) ((d.pull .tape).pull .tape)

theorem suppliedPositive {P : Signal} (p : Certified P)
    (u : Range Γ s') (v : Range Γ b) (d : Value Γ t) :
    Positive Γ (fun m x => supplied P (s' m x) (b m x) (lowPower (t m x))) := by
  unfold supplied
  apply v.all
  exact packedPositive p (v.roomBound.pull .index)
    (((u.mul u).add (Range.number Γ 18)).pull .index) (u.pull .index) Range.last.toValue
    (v.pull .index) (d.pull .index)

def carrying (P : Signal) (s t : m.X) :=
  s*s ≤ m.R.len t ∧ 8*s ≤ m.R.len t ∧ m.R.len t = lowPower t (8*s) ∧
    supplied P s (m.R.len t) (lowPower t)

theorem carryingPositive {P : Signal} (p : Certified P) :
    Positive (.pair .index .tape) (given (Γ := .index) (fun _ x t => carrying P x t)) := by
  let a := index.pull .tape
  let b := Value.last (Γ := .index)
  let l := b.len.toValue
  exact ((a.mul a).toValue.le l).pro.and (((a.eight.toValue.le l).pro).and
    ((l.eq (b.lowPower a.eight.toValue)).pro.and (suppliedPositive p a b.len b)))

def freight (P : Signal) : Condition .index :=
  largeData (fun _ x => 8*x+1) (fun _ x t => carrying P x t)

theorem freightRate : Value .index (fun _ x => 8*x+1) :=
  (index.eight.add (Range.one _)).toValue

theorem freightReads {P : Signal} (p : Certified P) : Reads .index (freight P) :=
  large_reads freightRate (carryingPositive p)

theorem freight_absolute {P : Signal} (p : Certified P) (d : Outside) (x : (base d).X) :
    freight P (base d) x ↔ freight P (outer d) (up d x) :=
  large_absolute freightRate (carryingPositive p) d x

theorem freight_accept [Engine.Wide m] {P : Signal} (p : Certified P) (h : Large s)
    (r : freight P m s) : Can s (fun d τ => freight P (outer d) (τ s)) := by
  have y : Linear s (8*s+1) := by
    refine ⟨9,?_⟩
    rw [Nat.cast_ofNat]
    have v : 1 ≤ s := by simpa using (h 1).le
    rw [mul_comm s 9]; counting
  exact large_accept freightRate (carryingPositive p) h (x := s) (tiny_scale h) y r

end
end Rank.Gap.Check
