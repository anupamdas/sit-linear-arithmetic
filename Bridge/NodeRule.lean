import Bridge.NodeCert
import Bridge.NodeEquation
import Bridge.ProvAt

/-!
# Fixed certificate rules for arithmetic descriptions

A certificate asserts existence and uniqueness of the described code,
as well as its syntactic type. Each arithmetic argument below uses
arbitrary words. The selected Hilbert line lists are independent of the
model, the proof being translated, and the literal arguments.
-/
namespace SIT.Sharp.Recast.Node
variable [View]
open Semantics Form Words Grammar MatrixScan
open FragLengthGraph (lengthF)
open Patterns (chain)
noncomputable section
variable {P : Type} {m : World}

inductive Field where
  | name | clear | active | formula | matrix
  deriving DecidableEq

def Field.valid : Field → Test
  | .name => fun _ w => w.isName
  | .clear => fun m w => w.isName ∧ w ≠ m.R.word (varWord 1)
  | .active => fun _ => Syntax.GuardTests.Active
  | .formula => tallies.form
  | .matrix => fun m => (Syntax.exam m).matrix

def Field.judge : (k : Field) → Graph [0] (coded k.valid)
  | .name => isName
  | .clear => unaryGraph _ (fun {Γ _} hw => hw.isName.and
      (hw.eq (Uniform.WNum.word Γ (varWord 1))).neg)
  | .active => unaryGraph _ (fun hw => Syntax.GuardTests.active_def hw)
  | .formula => isForm
  | .matrix => isMatrix

def Field.fact (k : Field) (A : Form P) :=
  NodeCert.cert k.judge.body ((fol P).atVar 0 A)

def Field.atLetter (k : Field) (i : P) := NodeCert.cert k.judge.body (hole i)

def Field.line (k : Field) (w : m.R.Word) := Node.line k.judge.body w

theorem Field.print (k : Field) (f : P → m.R.Word) (A : Form P) :
    Syntax.printed f (k.fact A) = k.line (Syntax.printed f A) :=
  line_print _ _ _

theorem Field.sat (k : Field) {m : Outside} (U : P → m.D → Prop) (σ : Val m.D) (i : P) :
    Aux.sat m.M U σ (k.atLetter i) ↔ State m k.valid (U i) :=
  sat_cert U σ k.judge (fun _ _ => Iff.rfl)

theorem Field.wf (k : Field) (i : P) : (k.atLetter i).WF :=
  NodeCert.cert_wf k.judge.wf (fun _ => trivial)

theorem Field.wf_fact (k : Field) {A : Form P} (ha : A.WF) : (k.fact A).WF := by
  apply NodeCert.cert_wf k.judge.wf
  intro i
  unfold Logic.atVar
  split
  · exact ha
  · exact ⟨trivial,ha⟩

theorem Field.sat_fact {m : Outside} (k : Field) {A : Form P} {U : P → m.D → Prop} (σ : Val m.D)
    {w : m.J.R.Word} (hw : k.valid m.J w) (e : ∀ τ, Aux.sat m.M U τ A ↔ τ 0 = m.v w.code) :
    Aux.sat m.M U σ (k.fact A) := by
  apply (sat_cert U σ k.judge (p := fun x => x = m.v w.code) ?_).mpr
  · exact state_of hw (fun _ => Iff.rfl)
  intro τ i
  unfold Logic.atVar
  split
  · next h => rw [h]; exact e τ
  · next h => simp [fol,Aux.sat,Str.atomic,Form.eq,h,e]

omit [View] in
theorem cert_sub (f : Fm) (A : Nat → Form P) (g : P → Nat → Form P) :
    (NodeCert.cert f A).subst g = NodeCert.cert f (fun j => (A j).subst g) := by
  simp only [NodeCert.cert,ex,conj,Form.eq,subst,subst_embed]

theorem Field.sub (k : Field) (W : List Nat) (i : P) :
    (k.atLetter i).subst (SIT.pass W 0) = k.fact ((fol P).prefix W (hole i 0)) := by
  rw [atLetter,cert_sub]; rfl

omit [View] in
private theorem chain_post {l : List Fm} {as : List (Form P)} {A B : Form P}
    (h : FragCalc.Stable Blocks.noInd (l ++ Blocks.base) (imp A B))
    (g : FragCalc.Stable Blocks.noInd (l ++ Blocks.base) (chain as A)) :
    FragCalc.Stable Blocks.noInd (l ++ Blocks.base) (chain as B) := by
  have aux : FragCalc.Stable Blocks.noInd (l ++ Blocks.base) (imp (chain as A) (chain as B)) := by
    clear g
    induction as with
    | nil => exact h
    | cons a as ih => exact (FragCalc.Stable.core _ _ P).post ih a
  exact aux.mp g

def Ready (Q : List Nat → Prop) : Prop :=
  ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) → Q W

omit [View] in
theorem Ready.both {Q R : List Nat → Prop} (h : Ready Q) (k : Ready R) :
    Ready (fun W => Q W ∧ R W) := by
  obtain ⟨a,f⟩ := h
  obtain ⟨b,g⟩ := k
  exact ⟨a ++ b,fun W hw l => ⟨f W hw (fun j hj => l j (by simp [hj])),
    g W hw (fun j hj => l j (by simp [hj]))⟩⟩

omit [View] in
theorem Ready.list {α : Type} (as : List α) (Q : List Nat → α → Prop)
    (h : ∀ a ∈ as, Ready (fun W => Q W a)) :
    Ready (fun W => ∀ a ∈ as, Q W a) := by
  induction as with
  | nil => exact ⟨[],by simp⟩
  | cons a as ih =>
    obtain ⟨xs,h⟩ := Ready.both (h a (by simp)) (ih (fun x hx => h _ (by simp [hx])))
    refine ⟨xs,?_⟩
    intro W hw l b hb
    rcases List.mem_cons.mp hb with rfl|hm
    · exact (h W hw l).1
    · exact (h W hw l).2 _ hm

theorem script (i : P) (A : Form P) (k : Field) (ps : List (Form P))
    (ha : A.WF) (fresh : ∀ j, j ≠ 0 → A.Fresh j)
    (proof : Derive (chain ps (k.fact A))) :
    Ready (fun W => ∃ ds, Works (ps.map (·.subst (SIT.pass W 0)))
      (k.fact (wrapped W A)) ds) := by
  obtain ⟨xs,h⟩ := Derive.template proof 0
  refine ⟨xs,?_⟩
  intro W hw cover
  obtain ⟨l,hb,g⟩ := h W cover
  have he : (chain ps (k.fact A)).subst (SIT.pass W 0) =
      chain (ps.map (·.subst (SIT.pass W 0))) ((k.fact A).subst (SIT.pass W 0)) := by
    clear proof g h
    induction ps with
    | nil => rfl
    | cons _ _ ih => exact congrArg (Form.imp _) ih
  rw [he] at g
  apply Recast.literal
  refine ⟨l,hb,chain_post ?_ g⟩
  have e := FragCalc.Stable.rewrap_context (ι := Blocks.noInd) (b := l ++ Blocks.base)
    (W := W) 0 (NodeCert.cert k.judge.body (hole (P := P) i))
    (NodeCert.cert_wf k.judge.wf (fun _ => trivial)) (fun _ => A)
    (fun _ => ha) (fun _ j hj => fresh _ (fun p => hw (p ▸ hj)))
  rw [cert_sub,cert_sub] at e
  unfold Field.fact
  rw [cert_sub]
  exact (FragCalc.Stable.modal _ _ P).eqv_fwd e

end
end SIT.Sharp.Recast.Node
