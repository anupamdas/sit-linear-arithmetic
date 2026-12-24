import SIT.SharpNodeLayout
import SIT.SharpNodeTests
import SIT.SharpNameProof

/-!
# Correctness of the description of a fixed formula

The only syntactic induction is on the standard terminal formula.
Each constructor theorem works in all zero-level worlds. The final
implication is an ordinary unconditioned derivation in T0.
-/
namespace SIT.Sharp.Node
open Semantics Words Form
open FragName.Templates (wrapped atArg wrap_wf)
noncomputable section

private theorem sat_wrap {W : List Nat} (hW : 0 ∉ W) {A : Fm} {m : World} {v : m.D}
    (h : ∀ σ, m.M.sat σ A ↔ σ 0 = v) (σ : Val m.D) :
    m.M.sat σ (wrapped W A) ↔ σ 0 = v :=
  FragName.Templates.sat_wrap (m := m.target) hW h σ

private theorem sat_desc (m : World) {W : List Nat} (hW : 0 ∉ W) (g : Names.Graph)
    (σ : Val m.D) : m.M.sat σ (FragName.Templates.desc W g) ↔
      σ 0 = m.R.emb (Words.pack (varWord g.index)) :=
  NameProof.sat_desc m.target hW g σ

def Describes (A : Fm) (ts : List Tok) :=
  A.WF ∧ ∀ (m : World) (σ : Val m.D), m.M.sat σ A ↔ σ 0 = (m.R.word ts).code

variable {W : List Nat} {a b c : Fm} {s t u : List Tok}

theorem describes_ref (hW : 0 ∉ W) (i : Nat) : Describes (ref W i) (varWord i) := by
  refine ⟨FragName.Templates.desc_wf _ _,?_⟩
  intro m σ
  rw [ref,sat_desc m hW,Names.index_encode,m.R.word_code]

theorem Describes.arg (h : Describes a s) (m : World) (σ : Val m.D) {i : Nat} (hi : i ≠ 0) :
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
  rw [MatrixScan.cons_eq]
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
  rw [MatrixScan.cons_eq,MatrixScan.append_eq]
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
  rw [MatrixScan.cons_eq,List.append_assoc,MatrixScan.append_eq,MatrixScan.append_eq]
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



theorem sat_terminal (hW : 0 ∉ W) (A : Fm) (m : FragModal.Model T0) (σ : Val m.D) :
    m.M.sat σ (desc W A) ↔ σ 0 = m.R.emb (code A) := by
  obtain ⟨R,H,e,hl⟩ := World.expands m
  let n : World := ⟨_,R,H,hl⟩
  rw [← m.R.toStandard.num_iff σ 0 (code A),← e]
  change n.M.sat σ (desc W A) ↔ n.M.sat σ (Numeral.num 0 (code A))
  rw [(desc_word hW A).2 n σ,n.R.toStandard.num_iff,n.R.word_code]
  rfl

theorem denotes (hW : 0 ∉ W) (A : Fm) :
    FragModal.Replay.Denotes T0 (desc W A) A :=
  ⟨(desc_word hW A).1,fun m σ => (sat_terminal hW A m σ).mpr⟩

theorem last_imp (hW : 0 ∉ W) (t : SIT.Graph.Test) (A : Fm) :
    T0.Proves (imp (UniformB.star t (desc W A)) (box t A)) :=
  (denotes hW A).tail t

end
end SIT.Sharp.Node
