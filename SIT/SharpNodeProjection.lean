import SIT.SharpNodeRule
import SIT.SharpNodeTruth
import SIT.SharpNameTemplates

/-!
# Projection of name certificates onto constructor input types

There are three name types. A plain name suffices for formation.
Atomic matrices exclude name 1. Guard variables exclude 1 through 4.
All inequalities are obtained from actual disjointness proofs and
fixed numeral introduction proofs.
-/
namespace SIT.Sharp.Node.Projection
open Form Semantics Words
open FragName.Templates (cert certified apart prev)
open Patterns (chain)
open Syntax (printed Works)
open Names (wrappedWord)
noncomputable section

abbrev F := Form Bool
variable {m : World} {W : List Nat} {z : Bool} {k : Field} {j : Nat}

def numeral (i : Nat) := Numeral.num 0 (pack (varWord i))
def introLiteral (W : List Nat) (i : Nat) :=
  all 0 (imp (numeral i) (ref W i))
def incl (i : Nat) : F :=
  all 0 (imp (numeral i).embed (hole true 0))
def excludes (i : Nat) : F :=
  all 0 (imp (hole false 0) (neg (numeral i).embed))
def denial (i : Nat) (x : m.R.Word) :=
  printed (fun _ : Bool => x) (excludes i)

theorem introduce (hw : 0 ∉ W) (i : Nat) : T0.Proves (introLiteral W i) := by
  refine (World.equivalent (A := introLiteral W i)
    ⟨Numeral.wf ..,(describes_ref hw i).1⟩).mpr ?_
  intro n σ
  simp only [introLiteral,numeral,Str.sat,(describes_ref hw i).2 n,n.R.toStandard.num_iff,n.R.word_code]
  exact fun _ h => h

private theorem exclude (i : Nat) :
    FragCalc.Provable T0.allowed T0.axioms
      (chain [incl i,apart (hole false) (hole true)] (excludes i)) := by
  have w : ((numeral i).embed : F).WF := (Aux.wf_embed _).mpr (Numeral.wf ..)
  refine Ordinary.complete_aux ⟨⟨w,trivial⟩,⟨trivial,trivial⟩,trivial,w⟩ ?_
  intro m U σ a b v hv h
  exact b v hv (a v h)

def requests : List Field := [.name,.clear,.active]
def forbidden : Field → List Nat
  | .active => [1,2,3,4]
  | .clear => [1]
  | _ => []

private theorem project (hk : k ∈ requests) (z : Bool) :
    FragCalc.Provable T0.allowed T0.axioms
      (chain (cert z (hole false) :: (forbidden k).map excludes) (k.atLetter false)) := by
  have w i : (excludes i).WF :=
    ⟨trivial,(Aux.wf_embed _).mpr (Numeral.wf ..)⟩
  have wf (js : List Nat) : (chain (js.map excludes) (k.atLetter false)).WF := by
    induction js with
    | nil => exact Field.wf ..
    | cons i js ih => exact ⟨w i,ih⟩
  refine Ordinary.complete_aux
    ⟨FragName.Templates.cert_wf z (fun _ => trivial),wf _⟩ ?_
  intro m U σ c
  have s := (NameProof.sat_cert m.target U z σ (A := hole false) (p := U false)
    (fun _ _ => Iff.rfl)).mp c
  have nm : State m Field.name.valid (U false) :=
    ⟨s.1,fun v hv => ⟨(s.2 v hv).1,(s.2 v hv).2.2⟩⟩
  obtain ⟨x,hx,e⟩ := nm.extract
  have avoid (i) (a : Aux.sat m.M U σ (excludes i)) : x ≠ m.R.word (varWord i) := by
    rintro rfl
    apply a _ ((e _).mpr rfl)
    rw [Aux.sat_embed,numeral,m.R.toStandard.num_iff,set_self]
    exact m.R.word_code _
  simp only [requests,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl
  · exact (Field.name.sat (m := m) U σ false).mpr nm
  · intro h
    exact (Field.clear.sat (m := m) U σ false).mpr
      (state_of (v := x) ⟨hx,avoid 1 h⟩ e)
  · intro a b c d
    exact (Field.active.sat (m := m) U σ false).mpr
      (state_of (v := x) ⟨hx,avoid 1 a,avoid 2 b,avoid 3 c,avoid 4 d⟩ e)

def first (W : List Nat) (i : Nat) := (incl i).subst (SIT.pass W 0)
def last (W : List Nat) (i : Nat) := (excludes i).subst (SIT.pass W 0)
def inputs (W : List Nat) (k : Field) (z : Bool) :=
  certified W false z :: (forbidden k).map (last W)
def output (W : List Nat) (k : Field) := k.fact (prev W false)

theorem deny (i : Nat) :
    Ready (fun W => ∃ ds, Works [first W i,FragName.Templates.different W] (last W i) ds) := by
  obtain ⟨xs,h⟩ := Syntax.literal_template (ps := [incl i,apart (hole false) (hole true)])
    (A := excludes i) (exclude i) 0
  exact ⟨xs,fun W _ c => h W c⟩

theorem lift (hk : k ∈ requests) (z : Bool) :
    Ready (fun W => ∃ ds, Works (inputs W k z) (output W k) ds) := by
  obtain ⟨xs,h⟩ := Syntax.literal_template
    (ps := cert z (hole false) :: (forbidden k).map excludes)
    (A := k.atLetter false) (project hk z) 0
  refine ⟨xs,?_⟩
  intro W _ c
  obtain ⟨ds,g⟩ := h W c
  have he : (cert z (hole false)).subst (SIT.pass W 0) = certified W false z := by
    cases z <;> simp only [certified,cert,FragName.Templates.zeroTest,conj,ex,Form.eq,
      subst_embed,subst,if_true,Bool.false_eq_true,if_false] <;> rfl
  rw [List.map_cons,List.map_map,he,Field.sub] at g
  exact ⟨ds,g⟩

theorem print_last (W : List Nat) (i : Nat) (f : Bool → m.R.Word) :
    printed f (last W i) = denial i (wrappedWord W (f false)) := by
  unfold last excludes denial printed
  rw [subst,subst,subst,subst,subst_embed,FragModal.Model.print,
    FragModal.Model.print,print_pass hasWords]
  simp only [excludes,FragModal.Model.print,FragModal.Model.print_embed]
  rfl

theorem print_first (W : List Nat) (i : Nat) (f : Bool → m.R.Word)
    (h : wrappedWord W (f true) = m.R.word (word (ref W i))) :
    printed f (first W i) = m.R.word (word (introLiteral W i)) := by
  unfold first incl printed
  rw [subst,subst,subst_embed,subst,FragModal.Model.print,FragModal.Model.print,
    FragModal.Model.print_embed,print_pass hasWords]
  change m.R.word [.all] ⋄ m.R.word (varWord 0) ⋄ m.R.word [.imp] ⋄
    m.R.word (word (numeral i)) ⋄ wrappedWord W (f true) = _
  rw [h]
  simp only [introLiteral,word]
  symm
  rw [MatrixScan.cons_eq m .all, MatrixScan.append_eq m (varWord 0), MatrixScan.cons_eq m .imp, MatrixScan.append_eq]


end
end SIT.Sharp.Node.Projection
