import SIT.FragNodeGraph
import SIT.FragCalcNameLiteral
import SIT.FragModalTail

/-!
# The fully marked conclusion and its terminal derivation

Each syntactic constructor uses a single copy of each child description.
The name descriptions are those printed by the binary name construction.
The equivalence at the conclusion transfers along the model expansion
by comparison with the corresponding numeral in the graph language.
-/
namespace SIT.FragNode
open Semantics Words Form FragScan FragPresentation
open FragTable (Model)
open FragName.Templates (wrapped atArg wrap_wf)
noncomputable section

noncomputable def unary (W : List Nat) (d : Tok) (a : Fm) : Fm :=
  wrapped W (ex 2 (conj ((ctor1 d).body) (atArg a 2)))

noncomputable def binary (W : List Nat) (d : Tok) (a b : Fm) : Fm :=
  wrapped W (ex 2 (ex 3 (conj ((ctor d).body) (conj (atArg a 2) (atArg b 3)))))

noncomputable def ternary (W : List Nat) (d : Tok) (a b c : Fm) : Fm :=
  wrapped W (ex 2 (ex 3 (ex 4 (conj ((ctor3 d).body)
    (conj (atArg a 2) (conj (atArg b 3) (atArg c 4)))))))

noncomputable def ref (W : List Nat) (i : Nat) := FragName.Templates.desc W (Names.encode i)

noncomputable def desc (W : List Nat) : Fm → Fm
  | .atom (.zero i) => unary W .zero (ref W i)
  | .atom (.eq i j) => binary W .eq (ref W i) (ref W j)
  | .atom (.succ i j) => binary W .succ (ref W i) (ref W j)
  | .atom (.le i j) => binary W .le (ref W i) (ref W j)
  | .atom (.add i j k) => ternary W .add (ref W i) (ref W j) (ref W k)
  | .atom (.mul i j k) => ternary W .mul (ref W i) (ref W j) (ref W k)
  | .hole i _ => nomatch i
  | .imp a b => binary W .imp (desc W a) (desc W b)
  | .iff a b => binary W .iff (desc W a) (desc W b)
  | .neg a => unary W .neg (desc W a)
  | .all i a => binary W .all (ref W i) (desc W a)
  | .bd i j a => ternary W .bd (ref W i) (ref W j) (desc W a)

private theorem sat_wrap {W : List Nat} (hW : 0 ∉ W) {A : Fm} {m : Model} {v : m.D}
    (h : ∀ σ, m.M.sat σ A ↔ σ 0 = v) (σ : Val m.D) :
    m.M.sat σ (wrapped W A) ↔ σ 0 = v :=
  FragName.Templates.sat_wrap (m := m.h.toGraphModel) hW h σ

private theorem sat_desc (m : Model) {W : List Nat} (hW : 0 ∉ W) (g : Names.Graph)
    (σ : Val m.D) : m.M.sat σ (FragName.Templates.desc W g) ↔
      σ 0 = m.R.emb (Words.pack (varWord g.index)) :=
  FragName.Templates.sat_desc (FragBuss.positive (Nat.le_refl _)) m.h.toGraphModel hW g σ

def Describes (A : Fm) (ts : List Tok) :=
  A.WF ∧ ∀ (m : Model) (σ : Val m.D), m.M.sat σ A ↔ σ 0 = (m.R.word ts).code

variable {W : List Nat} {a b c : Fm} {s t u : List Tok}

theorem describes_ref (hW : 0 ∉ W) (i : Nat) : Describes (ref W i) (varWord i) := by
  refine ⟨FragName.Templates.desc_wf _ _,?_⟩
  intro m σ
  rw [ref,sat_desc m hW,Names.index_encode,m.R.word_code]

theorem Describes.arg (h : Describes a s) (m : Model) (σ : Val m.D) {i : Nat} (hi : i ≠ 0) :
    m.M.sat σ (atArg a i) ↔ σ i = (m.R.word s).code := by
  rw [atArg,Logic.atVar,if_neg hi]
  change m.M.sat σ (all 0 (imp (Form.eq 0 i) a)) ↔ _
  simp [Str.sat,Form.eq,Str.atomic,h.2 m,hi]

theorem describes_unary (hW : 0 ∉ W) (d : Tok) (ha : Describes a s) :
    Describes (unary W d a) (d :: s) := by
  refine ⟨wrap_wf W ⟨(ctor1 d).wf,trivial,ha.1⟩,?_⟩
  intro m σ
  apply sat_wrap (m := m) hW
  intro τ
  rw [FragMatrixScan.cons_eq]
  simp only [Str.sat_ex,Str.sat_conj,(ctor1 d).sat,G1,ha.arg m _ (show 2 ≠ 0 by decide),
    set_self,set_other (show 0 ≠ 2 by decide)]
  constructor
  · rintro ⟨_,⟨p,hp,e⟩,rfl⟩
    cases FragWord.Word.code_inj m.ind hp
    exact e.symm
  · intro h; exact ⟨_,⟨_,rfl,h.symm⟩,rfl⟩

theorem describes_binary (hW : 0 ∉ W) (d : Tok) (ha : Describes a s) (hb : Describes b t) :
    Describes (binary W d a b) (d :: (s ++ t)) := by
  refine ⟨wrap_wf W ⟨(ctor d).wf,⟨trivial,ha.1⟩,trivial,hb.1⟩,?_⟩
  intro m σ
  apply sat_wrap (m := m) hW
  intro τ
  rw [FragMatrixScan.cons_eq,FragMatrixScan.append_eq]
  simp only [Str.sat_ex,Str.sat_conj,(ctor d).sat,G2,ha.arg m _ (show 2 ≠ 0 by decide),
    hb.arg m _ (show 3 ≠ 0 by decide),set_self,set_other (show 0 ≠ 2 by decide),
    set_other (show 0 ≠ 3 by decide),set_other (show 2 ≠ 3 by decide)]
  constructor
  · rintro ⟨_,_,⟨p,q,hp,hq,e⟩,rfl,rfl⟩
    rw [FragWord.Word.code_inj m.ind hp,FragWord.Word.code_inj m.ind hq] at e
    exact e.symm
  · intro h; exact ⟨_,_,⟨_,_,rfl,rfl,h.symm⟩,rfl,rfl⟩

theorem describes_ternary (hW : 0 ∉ W) (d : Tok) (ha : Describes a s) (hb : Describes b t)
    (hc : Describes c u) :
    Describes (ternary W d a b c) (d :: (s ++ t ++ u)) := by
  refine ⟨wrap_wf W ⟨(ctor3 d).wf,⟨trivial,ha.1⟩,⟨trivial,hb.1⟩,trivial,hc.1⟩,?_⟩
  intro m σ
  apply sat_wrap (m := m) hW
  intro τ
  rw [FragMatrixScan.cons_eq,List.append_assoc,FragMatrixScan.append_eq,FragMatrixScan.append_eq]
  simp only [Str.sat_ex,Str.sat_conj,(ctor3 d).sat,G3,ha.arg m _ (show 2 ≠ 0 by decide),
    hb.arg m _ (show 3 ≠ 0 by decide),hc.arg m _ (show 4 ≠ 0 by decide),
    set_self,set_other (show 0 ≠ 2 by decide),set_other (show 0 ≠ 3 by decide),
    set_other (show 2 ≠ 3 by decide),set_other (show 0 ≠ 4 by decide),
    set_other (show 2 ≠ 4 by decide),set_other (show 3 ≠ 4 by decide)]
  constructor
  · rintro ⟨_,_,_,⟨p,q,r,hp,hq,hr,e⟩,rfl,rfl,rfl⟩
    rw [FragWord.Word.code_inj m.ind hp,FragWord.Word.code_inj m.ind hq,
      FragWord.Word.code_inj m.ind hr] at e
    exact e.symm
  · intro h; exact ⟨_,_,_,⟨_,_,_,rfl,rfl,rfl,h.symm⟩,rfl,rfl,rfl⟩

theorem desc_word (hW : 0 ∉ W) (A : Fm) : Describes (desc W A) (word A) := by
  induction A with
  | hole i => cases i
  | atom p =>
    cases p with
    | zero x => exact describes_unary hW .zero (describes_ref hW x)
    | eq x y => exact describes_binary hW .eq (describes_ref hW x) (describes_ref hW y)
    | le x y => exact describes_binary hW .le (describes_ref hW x) (describes_ref hW y)
    | succ x y => exact describes_binary hW .succ (describes_ref hW x) (describes_ref hW y)
    | add x y z =>
      exact describes_ternary hW .add (describes_ref hW x) (describes_ref hW y) (describes_ref hW z)
    | mul x y z =>
      exact describes_ternary hW .mul (describes_ref hW x) (describes_ref hW y) (describes_ref hW z)
  | neg _ ih => exact describes_unary hW .neg ih
  | imp _ _ ih jh => exact describes_binary hW .imp ih jh
  | iff _ _ ih jh => exact describes_binary hW .iff ih jh
  | all x _ ih => exact describes_binary hW .all (describes_ref hW x) ih
  | bd x y _ ih => exact describes_ternary hW .bd (describes_ref hW x) (describes_ref hW y) ih


variable {T : FragModal.Theory} {L : Fm} {i : Nat}

theorem sat_terminal (expand : FragModal.Expansion T) (hW : 0 ∉ W) (A : Fm)
    (m : FragModal.Model T) (σ : Val m.D) :
    m.M.sat σ (desc W A) ↔ σ 0 = m.R.emb (code A) := by
  obtain ⟨R,H,e⟩ := expand m
  let n : Model := ⟨_,R,H⟩
  rw [← m.R.toStandard.num_iff σ 0 (code A),← e]
  change n.M.sat σ (desc W A) ↔ n.M.sat σ (Numeral.num 0 (code A))
  rw [(desc_word hW A).2 n σ,n.R.toStandard.num_iff,n.R.word_code]
  rfl

theorem denotes (expand : FragModal.Expansion T) (hW : 0 ∉ W) (A : Fm) :
    FragModal.Replay.Denotes T (desc W A) A :=
  ⟨(desc_word hW A).1,fun m σ => (sat_terminal expand hW A m σ).mpr⟩

/-- A fixed Hilbert proof for the last modus ponens of ordinary replay. -/
theorem last_imp (cl : Clean L) (hi : 1 ≤ i) (hW : 0 ∉ W) (t : SIT.Graph.Test) (A : Fm) :
    (theory L cl.wf i).Proves
      (imp (UniformB.star t (desc W A)) ((Fixed.withChecker t).box A)) :=
  (denotes (expansion cl hi) hW A).tail t

end
end SIT.FragNode
