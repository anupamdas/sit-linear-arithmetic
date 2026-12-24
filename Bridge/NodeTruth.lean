import Bridge.NodeLayout
import Bridge.NodeTests
import Bridge.NameProof

/-!
# Correctness of the description of a fixed formula

The only syntactic induction is on the standard terminal formula.
Each constructor theorem works over every interpreted domain. The final
implication is an ordinary unconditioned derivation in S.
-/
namespace SIT.Sharp.Recast.Node
variable [View]
open Semantics Words Form
open QNames (wrapped atArg wrap_wf)
noncomputable section

omit [View] in
private theorem sat_wrap {W : List Nat} (hW : 0 ∉ W) {A : Fm} {m : Outside} {v : m.D}
    (h : ∀ σ, m.M.sat σ A ↔ σ 0 = v) (σ : Val m.D) :
    m.M.sat σ (wrapped W A) ↔ σ 0 = v :=
  QNames.sat_wrap (m := m) hW h σ

private theorem sat_desc (m : Outside) {W : List Nat} (hW : 0 ∉ W) (g : Names.Graph)
    (σ : Val m.D) : m.M.sat σ (QNames.desc W g) ↔
      σ 0 = m.v (m.J.R.emb (Words.pack (varWord g.index))) :=
  NameProof.sat_desc m hW g σ

def Describes (A : Fm) (ts : List Tok) :=
  A.WF ∧ ∀ (m : Outside) (σ : Val m.D), m.M.sat σ A ↔ σ 0 = m.v (m.J.R.word ts).code

variable {W : List Nat} {a b c : Fm} {s t u : List Tok}

theorem describes_ref (hW : 0 ∉ W) (i : Nat) : Describes (ref W i) (varWord i) := by
  refine ⟨QNames.desc_wf _ _,?_⟩
  intro m σ
  rw [ref,sat_desc m hW,Names.index_encode,m.J.R.word_code]

theorem Describes.arg (h : Describes a s) (m : Outside) (σ : Val m.D) {i : Nat} (hi : i ≠ 0) :
    m.M.sat σ (atArg a i) ↔ σ i = m.v (m.J.R.word s).code := by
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
    cases m.winj hp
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
    rw [m.winj hp,m.winj hq] at e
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
    rw [m.winj hp,m.winj hq,
      m.winj hr] at e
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




theorem sat_terminal (hW : 0 ∉ W) (A : Fm) (m : Outside) (σ : Val m.D) :
    m.M.sat σ (desc W A) ↔ σ 0 = m.std.emb (code A) := by
  rw [(desc_word hW A).2 m σ,m.J.R.word_code,View.number]
  rfl

theorem last_imp (hW : 0 ∉ W) (t : SIT.Graph.Test) (A : Fm) :
    Source (imp (UniformB.star t (desc W A)) (box t A)) := by
  refine (equivalent (A := imp (UniformB.star t (desc W A)) (box t A))
    ⟨UniformB.star_wf _ (desc_word hW A).1,Blocks.B_wf _ _⟩).mpr ?_
  intro m σ h
  apply (FragModal.sat_box m.std t A σ).mpr
  have p := h (m.std.emb (code A)) ((sat_terminal hW A m _).mpr (set_self ..))
  simp only [UniformB.provAt,Str.sat,Form.eq,Str.atomic,Str.sat_ex,set_self,
    set_other (by decide : 0 ≠ 2),FragModal.sat_test t m.M,
    set_other (by decide : 2 ≠ 3)] at p
  exact p _ rfl

end
end SIT.Sharp.Recast.Node
