import Rank.LedgerExact
/-! # Local closure conditions for the finite structure -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {Γ : Frame}


def c₁ (d : Tok) (x : m.X) := concatenate (pack [d]) x
def c₂ (d : Tok) (x y : m.X) := c₁ d (concatenate x y)
def c₃ (d : Tok) (x y z : m.X) := c₂ d x (concatenate y z)
def keeps (L : MarksOn m) (x : m.X) (p : Prop) := L 0 x → L 2 x ∧ (p → L 3 x)
def atomLaws (L : MarksOn m) (x y z : m.X) :=
  L 1 x → L 1 y → L 1 z →
  let good := x ≠ (pack (varWord 1) : m.X) ∧ y ≠ (pack (varWord 1) : m.X) ∧ z ≠ (pack (varWord 1) : m.X)
  keeps L (c₁ .zero x) good ∧
  (∀ d ∈ [Tok.eq,.succ,.le], keeps L (c₂ d x y) good) ∧
  (∀ d ∈ [Tok.add,.mul], keeps L (c₃ d x y z) good)

def logLaws (L : MarksOn m) (x y z : m.X) :=
  (L 2 x → keeps L (c₁ .neg x) (L 3 x)) ∧
  (L 2 x → L 2 y → keeps L (c₂ .imp x y) (L 3 x ∧ L 3 y) ∧
    keeps L (c₂ .iff x y) (L 3 x ∧ L 3 y)) ∧
  (L 1 x → L 2 y → L 0 (c₂ .all x y) → L 2 (c₂ .all x y)) ∧
  (L 1 x → L 1 y → L 2 z → L 0 (c₃ .bd x y z) → L 2 (c₃ .bd x y z)) ∧
  (L 1 x → L 2 y → L 3 z → sharpCode L x y → L 0 (c₂ .all x (c₂ .imp y z)) →
    L 3 (c₂ .all x (c₂ .imp y z)))

def proofLaws (L : MarksOn m) (x y : m.X) :=
  (L 4 x → L 2 y → L 4 (c₂ .imp x y) → L 4 y) ∧
  (L 1 x → L 4 y → L 0 (c₂ .all x y) → L 4 (c₂ .all x y))

def laws : Signal := fun _ L => ∀ x, L 0 x → ∀ y, L 0 y → ∀ z, L 0 z →
  atomLaws L x y z ∧ logLaws L x y z ∧ proofLaws L x y

def spec (ps fs : List Fm) : Signal := fun m L =>
  nameLaw m L ∧ laws m L ∧ axiomLaw m L ∧
  (∀ a ∈ ps, L 0 (code a) → L 4 (code a)) ∧ (∀ a ∈ fs, ¬L 4 (code a))

variable {R : ∀ m : Engine, Γ.Args m → MarksOn m} {f g a : Expression Γ}

theorem oneVal (d : Tok) (x : Value Γ f) : Value Γ (fun m u => c₁ d (f m u)) :=
  (numeral Γ (pack [d])).toValue.concatenate x

theorem twoVal (d : Tok) (x : Value Γ f) (y : Value Γ g) :
    Value Γ (fun m u => c₂ d (f m u) (g m u)) := oneVal d (x.concatenate y)

theorem threeVal (d : Tok) (x : Value Γ f) (y : Value Γ g) (z : Value Γ a) :
    Value Γ (fun m u => c₃ d (f m u) (g m u) (a m u)) := twoVal d x (y.concatenate z)

theorem kept {P : Condition Γ} (k : Kit Γ R) (x : Value Γ f) (p : Signed Γ P) :
    Signed Γ (fun m u => keeps (R m u) (f m u) (P m u)) :=
  (k.read 0 x).imp ((k.read 2 x).and (p.imp (k.read 3 x)))

theorem atomSigned (k : Kit Γ R) (x : Value Γ f) (y : Value Γ g) (z : Value Γ a) :
    Signed Γ (fun m u => atomLaws (R m u) (f m u) (g m u) (a m u)) := by
  let i := (numeral Γ (pack (varWord 1))).toValue
  have good := (x.ne i).and ((y.ne i).and (z.ne i))
  unfold atomLaws
  apply (k.read 1 x).imp
  apply (k.read 1 y).imp
  apply (k.read 1 z).imp
  apply (kept k (oneVal .zero x) good).and
  apply Signed.and
  · apply Signed.every
    exact fun d _ => kept k (twoVal d x y) good
  apply Signed.every
  exact fun d _ => kept k (threeVal d x y z) good

theorem logSigned (t : Packet Γ R) (x : Value Γ f) (y : Value Γ g) (z : Value Γ a) :
    Signed Γ (fun m u => logLaws (R m u) (f m u) (g m u) (a m u)) := by
  have k := t (here Γ)
  have both := (k.read 3 x).and (k.read 3 y)
  have b := twoVal .all x y
  have c := threeVal .bd x y z
  have d := twoVal .all x (twoVal .imp y z)
  unfold logLaws
  apply ((k.read 2 x).imp (kept k (oneVal .neg x) (k.read 3 x))).and
  apply ((k.read 2 x).imp ((k.read 2 y).imp
    ((kept k (twoVal .imp x y) both).and (kept k (twoVal .iff x y) both)))).and
  apply ((k.read 1 x).imp ((k.read 2 y).imp ((k.read 0 b).imp (k.read 2 b)))).and
  apply ((k.read 1 x).imp ((k.read 1 y).imp ((k.read 2 z).imp ((k.read 0 c).imp (k.read 2 c))))).and
  exact (k.read 1 x).imp ((k.read 2 y).imp ((k.read 3 z).imp
    ((sharpSigned t x y).imp ((k.read 0 d).imp (k.read 3 d)))))

end
end Rank.Gap.Check

