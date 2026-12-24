import SIT.OrdinaryChecker
import SIT.NodeLayout
import SIT.LiftEnd
import SIT.ModelPrint

/-! The fixed conclusion is recovered exactly, including every unary name. -/
namespace SIT.NodeLayout
open Semantics Form Scan Words
open Param (Model)
open NameDescriptions (wrap_wf sat_wrap atArg sat_desc)
open Stable (literal_append literal_cons)

def Describes (A : Fm) (ts : List Tok) :=
  A.WF ∧ ∀ (m : Model) (σ : Val m.D), m.M.sat σ A ↔ σ 0 = (m.R.word ts).code

variable {W : List Nat} {a b c : Fm} {s t u : List Tok}

theorem describes_ref (hW : 0 ∉ W) (i : Nat) : Describes (ref W i) (varWord i) := by
  refine ⟨NameDescriptions.desc_wf _ _,?_⟩
  intro m σ
  rw [ref,sat_desc m hW,Names.index_encode,m.R.word_code]

theorem Describes.arg (h : Describes a s) (m : Model) (σ : Val m.D) {i : Nat} (hi : i ≠ 0) :
    m.M.sat σ (atArg a i) ↔ σ i = (m.R.word s).code := by
  rw [atArg,Logic.atVar,if_neg hi]
  change m.M.sat σ (all 0 (imp (Form.eq 0 i) a)) ↔ _
  simp [Str.sat,Form.eq,Str.atomic,h.2 m,hi]

theorem describes_unary (hW : 0 ∉ W) (d : Tok) (ha : Describes a s) :
    Describes (unary W d a) (d :: s) := by
  refine ⟨wrap_wf W ⟨Aux.ctor1_wf d,trivial,ha.1⟩,?_⟩
  intro m σ
  apply sat_wrap (m := m) hW
  intro τ
  rw [literal_cons]
  simp only [Str.sat_ex,Str.sat_conj,Aux.sat_ctor1,ha.arg m _ (show 2 ≠ 0 by decide),
    set_self,set_other (show 0 ≠ 2 by decide)]
  constructor
  · rintro ⟨_,⟨p,hp,e⟩,rfl⟩
    cases RingOps.Word.code_inj m.ind hp
    exact e.symm
  · intro h; exact ⟨_,⟨_,rfl,h.symm⟩,rfl⟩

theorem describes_binary (hW : 0 ∉ W) (d : Tok) (ha : Describes a s) (hb : Describes b t) :
    Describes (binary W d a b) (d :: (s ++ t)) := by
  refine ⟨wrap_wf W ⟨Aux.ctor_wf d,⟨trivial,ha.1⟩,trivial,hb.1⟩,?_⟩
  intro m σ
  apply sat_wrap (m := m) hW
  intro τ
  rw [literal_cons,literal_append]
  simp only [Str.sat_ex,Str.sat_conj,Aux.sat_ctor,ha.arg m _ (show 2 ≠ 0 by decide),
    hb.arg m _ (show 3 ≠ 0 by decide),set_self,set_other (show 0 ≠ 2 by decide),
    set_other (show 0 ≠ 3 by decide),set_other (show 2 ≠ 3 by decide)]
  constructor
  · rintro ⟨_,_,⟨p,q,hp,hq,e⟩,rfl,rfl⟩
    rw [RingOps.Word.code_inj m.ind hp,RingOps.Word.code_inj m.ind hq] at e
    exact e.symm
  · intro h; exact ⟨_,_,⟨_,_,rfl,rfl,h.symm⟩,rfl,rfl⟩

theorem describes_ternary (hW : 0 ∉ W) (d : Tok) (ha : Describes a s) (hb : Describes b t)
    (hc : Describes c u) :
    Describes (ternary W d a b c) (d :: (s ++ t ++ u)) := by
  refine ⟨wrap_wf W ⟨Aux.ctor3_wf d,⟨trivial,ha.1⟩,⟨trivial,hb.1⟩,trivial,hc.1⟩,?_⟩
  intro m σ
  apply sat_wrap (m := m) hW
  intro τ
  rw [literal_cons,List.append_assoc,literal_append,literal_append]
  simp only [Str.sat_ex,Str.sat_conj,Aux.sat_ctor3,ha.arg m _ (show 2 ≠ 0 by decide),
    hb.arg m _ (show 3 ≠ 0 by decide),hc.arg m _ (show 4 ≠ 0 by decide),
    set_self,set_other (show 0 ≠ 2 by decide),set_other (show 0 ≠ 3 by decide),
    set_other (show 2 ≠ 3 by decide),set_other (show 0 ≠ 4 by decide),
    set_other (show 2 ≠ 4 by decide),set_other (show 3 ≠ 4 by decide)]
  constructor
  · rintro ⟨_,_,_,⟨p,q,r,hp,hq,hr,e⟩,rfl,rfl,rfl⟩
    rw [RingOps.Word.code_inj m.ind hp,RingOps.Word.code_inj m.ind hq,
      RingOps.Word.code_inj m.ind hr] at e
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

theorem describes (hW : 0 ∉ W) (A : Fm) : UniformB.DescribesCode (desc W A) A := by
  refine ⟨(desc_word hW A).1,?_⟩
  intro m σ
  rw [(desc_word hW A).2 m σ,m.R.word_code]
  rfl

theorem last_imp (hW : 0 ∉ W) (A : Fm) :
    Provable Arithmetic.base (imp (UniformB.star OrdinaryH.checker (desc W A))
      (OrdinaryH.theory.box A)) := OrdinaryH.reads.last_imp (describes hW A)

end SIT.NodeLayout
