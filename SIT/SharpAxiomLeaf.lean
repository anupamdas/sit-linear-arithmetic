import SIT.SharpAxiomBlocks
import SIT.SharpNameTemplates

/-!
# Literal leaf proofs for axiom diagrams

The input name proofs contain an additional zero flag. For each flag
one fixed theorem projects them onto the name certificate of the
structural test. The name predicates in these two certificates have
the same interpretation in every zero-level model.
-/
namespace SIT.Sharp.Axiom
open Semantics Form Syntax Words
open FragName.Templates (cert certified zeroTest prev literalStatement headers)
open Sharp.Names (certificate wrappedWord Valid)
open FragModal.Model (print print_embed)
noncomputable section
variable {m : World} {q : m.R.Word} {W : List Nat} {f : Env m}

theorem project_name (z : Bool) :
    FragCalc.Provable T0.allowed T0.axioms
      (imp (cert z (hole false)) (NodeCert.cert Node.isName.body (hole false))) := by
  apply Ordinary.complete_aux
  · exact ⟨FragName.Templates.cert_wf _ (fun _ => trivial),
      NodeCert.cert_wf Node.isName.wf (fun _ => trivial)⟩
  intro m U σ h
  have typed := (NameProof.sat_cert m.target U z σ
    (A := hole false) (p := U false) (fun _ _ => Iff.rfl)).mp h
  apply (Node.sat_cert (m := m) U σ Node.isName
    (A := hole false) (p := U false) (fun _ _ => Iff.rfl)).mpr
  exact ⟨typed.1,fun a ha => ⟨(typed.2 a ha).1,(typed.2 a ha).2.2⟩⟩

theorem print_cert {P : Type} (B : Fm) (f : P → m.R.Word) (a : P) :
    printed f ((NodeCert.cert B (hole a)).subst (SIT.pass W 0)) =
      Node.line B (wrappedWord W (f a)) := by
  have e : (NodeCert.cert B (hole a)).subst (SIT.pass W 0) =
      NodeCert.cert B ((fol P).atVar 0 (SIT.pass W 0 a 0)) := by
    simp only [NodeCert.cert,conj,ex,subst,subst_embed,Form.eq]
    rfl
  rw [e,Node.line_print]
  exact congrArg (Node.line B) (Node.print_pass (m := m.target) hasWords W f a)

theorem print_apart (f : Env m) (a b : Term) :
    printed f ((all 0 (imp (hole a 0) (neg (hole b 0)))).subst (SIT.pass W 0)) =
      Sharp.Names.separated (wrappedWord W (f a)) (wrappedWord W (f b)) := by
  rw [subst,subst,subst,subst,subst]
  unfold printed
  rw [print,print,print,Node.print_pass hasWords,Node.print_pass hasWords]
  rfl

structure Projections (W : List Nat) where
  rows : Bool → List (Form Bool)
  works : ∀ z (m : World) (q x : m.R.Word), Syntax.Good q → Valid x →
    m.stream.member q (certificate z (wrappedWord W x)) →
      m.stream.accept (labels m) (q ⋄ block (fun _ => x) (rows z))
        (Node.line Node.isName.body (wrappedWord W x))

private theorem project_one (z : Bool) :
    ∃ ns : List Nat, ∀ W : List Nat, (∀ i ∈ ns, i ≠ 0 → i ∈ W) →
      ∃ ds : List (Form Bool), ∀ (m : World) (q x : m.R.Word), Syntax.Good q → Valid x →
      m.stream.member q (certificate z (wrappedWord W x)) →
      m.stream.accept (labels m) (q ⋄ block (fun _ => x) ds)
        (Node.line Node.isName.body (wrappedWord W x)) := by
  obtain ⟨xs,e⟩ := literal_template (ps := [cert z (hole false)])
    (A := NodeCert.cert Node.isName.body (hole false)) (project_name z) 0
  refine ⟨xs,?_⟩
  intro W hw
  obtain ⟨ds,h⟩ := e W hw
  refine ⟨ds,?_⟩
  intro m q x g hx hc
  rw [← print_cert (f := fun _ : Bool => x) Node.isName.body false]
  apply h m q (fun _ => x) g (fun _ => hx.1) (fun _ => hx.2)
  intro B hb
  simp only [List.map_cons,List.map_nil,List.mem_singleton] at hb
  subst B
  have eq : (cert z (hole false)).subst (SIT.pass W 0) = certified W false z := by
    cases z <;> simp only [certified,cert,zeroTest,conj,ex,subst_embed,subst,Form.eq,
      if_true,Bool.false_eq_true,if_false] <;> rfl
  rw [eq,Sharp.Names.print_certified]
  exact hc

theorem projections :
    ∃ ns : List Nat, ∀ W : List Nat, (∀ i ∈ ns, i ≠ 0 → i ∈ W) → Nonempty (Projections W) := by
  obtain ⟨xs,x⟩ := project_one false
  obtain ⟨ys,y⟩ := project_one true
  refine ⟨xs ++ ys,?_⟩
  intro W hw
  obtain ⟨ds,d⟩ := x W (fun i hi => hw i (List.mem_append_left _ hi))
  obtain ⟨es,e⟩ := y W (fun i hi => hw i (List.mem_append_right _ hi))
  refine ⟨⟨fun z => if z then es else ds,?_⟩⟩
  intro z
  cases z
  · exact d
  · exact e

def asTerm (t : Term) (A : Form Bool) := A.subst (fun _ => hole t)

theorem print_asTerm (f : Env m) (t : Term) (A : Form Bool) :
    printed f (asTerm t A) = printed (fun _ => f t) A := by
  unfold asTerm printed
  induction A with
  | atom | hole => rfl
  | _ => simp_all only [subst,print]

theorem block_asTerm (f : Env m) (t : Term) (ds : List (Form Bool)) :
    block f (ds.map (asTerm t)) = block (fun _ => f t) ds := by
  induction ds with
  | nil => rfl
  | cons B ds ih =>
    change (printed f (asTerm t B) ⋄ m.stream.sep) ⋄ block f (ds.map (asTerm t)) =
      (printed (fun _ => f t) B ⋄ m.stream.sep) ⋄ block (fun _ => f t) ds
    rw [print_asTerm,ih]

end
end SIT.Sharp.Axiom
