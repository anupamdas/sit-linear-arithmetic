import SIT.Structural
import SIT.Words

/-!
# The diagonal argument in the relational Hilbert calculus

Numerals are unary relations. Applying a formula to a numeral is a
guarded universal quantification. A supplied binary formula represents
the code of applying a formula to its own code.

The graph representation and numeral existence statements below are
hypotheses about the arithmetic, not conclusions from syntactic coding.
The two implications of the fixed point are derived in the Hilbert
calculus from these hypotheses and vacuity. No fixed point is assumed.
-/

namespace SIT.Diagonal
open Form Words

/-- The intended free variables of graph and pr are (y,x) and x.
    The variable of num is its first argument, the numeral its second. -/
structure Data where
  x : Nat
  y : Nat
  num : Nat → Nat → Fm
  graph : Fm
  pr : Fm

namespace Data

def app (d : Data) (i n : Nat) (A : Fm) : Fm :=
  all i ((d.num i n).imp A)

def box (d : Data) (A : Fm) : Fm :=
  d.app d.x (code A) d.pr

def diagonal (d : Data) (A : Fm) : Fm :=
  d.app d.y (code A) A

def diagCode (d : Data) (A : Fm) : Nat :=
  code (d.diagonal A)

def indirect (d : Data) : Fm :=
  all d.x (d.graph.imp d.pr)

def seed (d : Data) : Fm :=
  d.indirect.imp bot

def fixed (d : Data) : Fm :=
  d.diagonal d.seed

/-- The number used on the output side of the graph is literally the
    code of the final sentence. -/
theorem code_fixed (d : Data) : d.diagCode d.seed = code d.fixed := rfl

end Data

/-- Arithmetic and variable conditions sufficient for the proof. For each
    standard input formula the graph is correct at its code. The reverse
    implication in this graph equivalence supplies the value and the
    forward implication excludes additional values. -/
structure Laws (b : List Fm) (d : Data) : Prop where
  represents : ∀ A : Fm, Provable b ((d.num d.y (code A)).imp
    (d.graph.iff (d.num d.x (d.diagCode A))))
  existsNum : ∀ n, Provable b (ex d.y (d.num d.y n))
  inputVac : ∀ n, Provable b ((d.num d.y n).imp (all d.x (d.num d.y n)))
  outputVac : ∀ n, Provable b ((d.num d.x n).imp (all d.y (d.num d.x n)))
  prVac : Provable b (d.pr.imp (all d.y d.pr))

/-- Ordinary syntactic conditions for using the result with closed sentences. -/
structure WellFormed (d : Data) : Prop where
  distinct : d.x ≠ d.y
  numWF : ∀ i n, (d.num i n).WF
  numFresh : ∀ i n j, j ≠ i → (d.num i n).Fresh j
  prWF : d.pr.WF
  prFresh : ∀ j, j ≠ d.x → d.pr.Fresh j
  graphWF : d.graph.WF
  graphFresh : ∀ j, j ≠ d.x → j ≠ d.y → d.graph.Fresh j

variable {b : List Fm} {d : Data}

/-- The three vacuity hypotheses need no additional arithmetic facts. -/
theorem Laws.ofWellFormed (hw : WellFormed d)
    (rep : ∀ A : Fm, Provable b ((d.num d.y (code A)).imp
      (d.graph.iff (d.num d.x (d.diagCode A)))))
    (ne : ∀ n, Provable b (ex d.y (d.num d.y n))) : Laws b d where
  represents := rep
  existsNum := ne
  inputVac _ := .vac_of_fresh (hw.numWF _ _) (hw.numFresh _ _ _ hw.distinct)
  outputVac _ := .vac_of_fresh (hw.numWF _ _) (hw.numFresh _ _ _ hw.distinct.symm)
  prVac := .vac_of_fresh hw.prWF (hw.prFresh _ hw.distinct.symm)

theorem WellFormed.box (hw : WellFormed d) (A : Fm) :
    (d.box A).WF ∧ ∀ j, (d.box A).Fresh j := by
  refine ⟨⟨hw.numWF _ _, hw.prWF⟩, ?_⟩
  intro j
  by_cases h : j = d.x
  · exact Or.inl h
  · exact Or.inr ⟨hw.numFresh _ _ _ h, hw.prFresh _ h⟩

theorem WellFormed.fixed (hw : WellFormed d) :
    d.fixed.WF ∧ ∀ j, d.fixed.Fresh j := by
  refine ⟨⟨hw.numWF _ _, ⟨⟨hw.graphWF, hw.prWF⟩, True.intro⟩⟩, ?_⟩
  intro j
  by_cases hy : j = d.y
  · exact Or.inl hy
  · refine Or.inr ⟨hw.numFresh _ _ _ hy, ?_, ?_⟩
    · by_cases hx : j = d.x
      · exact Or.inl hx
      · exact Or.inr ⟨hw.graphFresh _ hx hy, hw.prFresh _ hx⟩
    · simp [Form.bot, Fresh, Form.eq, Atom.vars]
      exact Decidable.em _

section Reasoning
variable {N A B P : Fm} {i : Nat}

/-- Move a theorem under a universal quantifier while retaining a
    vacuous antecedent. -/
private theorem underAll (vac : Provable b (N.imp (all i N)))
    (h : Provable b (N.imp A)) : Provable b (N.imp (all i A)) := by
  let k := HProp.hilbertModal b Empty
  exact k.chain vac (k.allMono h i)

/-- Contravariant replacement of a guard inside a quantifier. -/
private theorem guardChange (vac : Provable b (N.imp (all i N)))
    (h : Provable b (N.imp (A.imp B))) (P : Fm) :
    Provable b (N.imp ((all i (B.imp P)).imp (all i (A.imp P)))) := by
  let k := HProp.hilbertModal b Empty
  exact k.chain (underAll vac (k.chain h (k.composition A B P))) (k.dist _ _ _)

/-- A nonempty guard can be discharged when the conclusion is
    independent of the bound variable. -/
private theorem removeGuard (ne : Provable b (ex i N))
    (vac : Provable b (B.imp (all i B))) :
    Provable b ((all i (N.imp B)).imp B) := by
  let k := HProp.hilbertModal b Empty
  have h : Provable b (B.neg.imp ((all i (N.imp B)).imp (all i N.neg))) :=
    k.chain (underAll (k.vac_neg vac) (k.swap (k.cp N B))) (k.dist _ _ _)
  have h' : Provable b (B.neg.imp (all i (N.imp B)).neg) :=
    k.mp (k.swap (k.chain h (k.cp _ _))) ne
  exact k.mp (k.cl _ _) h'

end Reasoning

/-- Specializing the graph at the code of an arbitrary formula turns
    the indirect provability test into the test at the diagonal code. -/
theorem Laws.specialize (h : Laws b d) (A : Fm) :
    Provable b ((d.num d.y (code A)).imp ((d.box (d.diagonal A)).imp d.indirect)) ∧
    Provable b ((d.num d.y (code A)).imp (d.indirect.imp (d.box (d.diagonal A)))) := by
  let k := HProp.hilbertModal b Empty
  exact ⟨guardChange (h.inputVac _) (k.chain (h.represents A) (k.iL _ _)) d.pr,
         guardChange (h.inputVac _) (k.chain (h.represents A) (k.iR _ _)) d.pr⟩

private theorem targetVac (h : Laws b d) (A : Fm) :
    Provable b (((d.box A).imp bot).imp (all d.y ((d.box A).imp bot))) := by
  let k := HProp.hilbertModal b Empty
  have hv : Provable b ((d.box A).imp (all d.y (d.box A))) :=
    k.vac_all d.x (Or.inr (k.vac_imp (h.outputVac _) h.prVac))
  have hb : Provable b ((bot : Fm).imp (all d.y bot)) :=
    k.vac_neg (k.vac_all 0 (by
      by_cases h0 : d.y = 0
      · exact Or.inl h0
      · exact Or.inr (k.atomVac (.eq 0 0) _ (by simp [Atom.vars, h0]))))
  exact k.vac_imp hv hb

/-- The forward fixed-point projection as an actual Hilbert theorem. -/
theorem Laws.forward (h : Laws b d) :
    Provable b (d.fixed.imp ((d.box d.fixed).imp bot)) := by
  let k := HProp.hilbertModal b Empty
  have h₁ : Provable b ((d.num d.y (code d.seed)).imp
      (d.seed.imp ((d.box d.fixed).imp bot))) :=
    k.chain (h.specialize d.seed).1 (k.composition _ _ bot)
  have h₂ := k.mp (k.s _ _ _) h₁
  exact k.chain (k.allMono h₂ d.y) (removeGuard (h.existsNum _) (targetVac h d.fixed))

/-- The reverse projection uses no witness extraction. -/
theorem Laws.reverse (h : Laws b d) :
    Provable b (((d.box d.fixed).imp bot).imp d.fixed) := by
  let k := HProp.hilbertModal b Empty
  have h₁ : Provable b ((d.num d.y (code d.seed)).imp
      (((d.box d.fixed).imp bot).imp d.seed)) :=
    k.chain (h.specialize d.seed).2 (k.composition _ _ bot)
  exact underAll (targetVac h d.fixed) (k.swap h₁)

theorem Laws.fixedPoint (h : Laws b d) :
    Provable b (d.fixed.iff ((d.box d.fixed).imp bot)) :=
  (Provable.ax (.iI _ _)).mp h.forward |>.mp h.reverse

namespace Data

/-- A literal prefix suffices for the diagonal operation. In particular
    the code map does not have to parse a formula or search for a name. -/
def header (d : Data) (n : Nat) : List Tok :=
  Tok.all :: (varWord d.y ++ Tok.imp :: word (d.num d.y n))

theorem diagonal_word (d : Data) (A : Fm) :
    word (d.diagonal A) = d.header (code A) ++ word A := by
  simp [diagonal, app, word, header, List.append_assoc]

/-- A total map on numbers, also defined on numbers that do not code formulas.
    The subtracted power of 16 removes the sentinel of the header. -/
def applyCode (d : Data) (n : Nat) : Nat :=
  let u := d.header n
  pack u + 16 ^ u.length * n - 16 ^ u.length

theorem applyCode_code (d : Data) (A : Fm) : d.applyCode (code A) = d.diagCode A := by
  change _ = pack (word (d.diagonal A))
  rw [diagonal_word]
  exact Nat.sub_eq_of_eq_add (pack_append (d.header (code A)) (word A)).symm

theorem applyCode_seed (d : Data) : d.applyCode (code d.seed) = code d.fixed :=
  (d.applyCode_code d.seed).trans d.code_fixed

end Data

/-- A stronger, purely numerical graph hypothesis implies the local one.
    The hypothesis concerns the explicit prefix function at standard
    inputs, independently of the formula eventually diagonalized. -/
theorem Laws.ofNumericGraph (hw : WellFormed d)
    (rep : ∀ n, Provable b ((d.num d.y n).imp (d.graph.iff (d.num d.x (d.applyCode n)))))
    (ne : ∀ n, Provable b (ex d.y (d.num d.y n))) : Laws b d := by
  apply Laws.ofWellFormed hw _ ne
  intro A
  simpa only [Data.applyCode_code] using rep (code A)

end SIT.Diagonal
