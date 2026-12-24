import Bridge.AxiomKit
import Bridge.CertJobs
import Bridge.BindJobs
import Bridge.CertBlock

/-!
# Combining the finite name requests

The number of requests is independent of the length of each retained
key. The axiom diagram, displayed formula operands, and guard supply
all the necessary comparisons. The generalization rule asks only for
the outer name. Unused requests may all compare the shortest name.
-/
namespace SIT.Sharp.Recast.Replay
variable [View]
open FragDef FragLengthGraph Names
open CertTape (Local.Job)
noncomputable section
variable {m : World} {p B q : m.R.Word} {W : List Nat} {d : Nat}
  {u : Build.Data p d W} {c : Axiom.Collection W} {Γ : Ctx m.D}

inductive Query (W : List Nat)
  | general
  | axiomCase (j : Axiom.Job W)
  | operand (j : CertTape.Local.Job)
  | binder (j : Nat × Nat)

def queries (c : Axiom.Collection W) : List (Query W) :=
  .general :: ((Axiom.jobs c.scripts).map Query.axiomCase ++
    (CertTape.Local.jobList.map Query.operand ++ Node.Bind.jobList.map Query.binder))

def ask (u : Build.Data p d W) (B : m.R.Word) : Query W → Request m → Prop
  | .general => quantifier B
  | .axiomCase j => Axiom.task B j
  | .operand j => CertTape.Local.task u B j
  | .binder j => Node.Bind.task B j

theorem asked (u : Build.Data p d W) (B : m.R.Word) (j : Query W) (hj : j ∈ queries c) :
    Asked B (ask u B j) := by
  cases j with
  | general => exact quantifier_asked B
  | axiomCase j => exact Axiom.asked (L := c.scripts) B (t := j) (by simpa [queries] using hj)
  | operand j => exact CertTape.Local.asked u B (j := j) (by simpa [queries] using hj)
  | binder j => exact Node.Bind.asked B (t := j) (by simpa [queries] using hj)

theorem read (hr : u.Readers Γ) {A : WFn m.h Γ} (ha : Counted m Γ A) (j : Query W) :
    Names.Reader m Γ (fun y => ask u (A y) j) := by
  cases j with
  | general => exact quantifier_reader ha.toWordDef
  | axiomCase j => exact Axiom.read_task ha j
  | operand j => exact CertTape.Local.read_task hr ha j
  | binder j => exact Node.Bind.read_task ha j

abbrev AnswersAt (u : Build.Data p d W) (c : Axiom.Collection W) :=
  Answers u (queries c) (ask u)

theorem plain (h : AnswersAt u c B q) :
    Answers u CertTape.Local.jobList (CertTape.Local.task u) B q :=
  fun j hj => h (.operand j) (by simp [queries,hj])

theorem guard (h : AnswersAt u c B q) :
    Answers u Node.Bind.jobList Node.Bind.task B q :=
  fun j hj => h (.binder j) (by simp [queries,hj])

def Done (u : Build.Data p d W) (c : Axiom.Collection W) (q : m.R.Word) :=
  ∀ B, Mark.retained lengthF p d B → CertTape.More u (AnswersAt u c) B q

theorem Done.records (h : Done u c q) : Axiom.Records u c.scripts q :=
  fun B g => ⟨(h B g).1, fun j hj => (h B g).2 (.axiomCase j) (by simp [queries,hj])⟩

theorem Done.certificates (h : Done u c q) : Padded.Certificates q u :=
  Names.certificates (xs := queries c) (H := ask u) h ⟨.general,List.mem_cons_self ..,fun _ => rfl⟩

theorem Done.kit (h : Done u c q) (hw : 0 ∉ W) (depth : 14 ≤ d)
    (fixed : Padded.fixedDepth ≤ d) (hr : u.Readers Γ) :
    ∃ R, Padded.RowReader m Γ p R ∧
      Padded.AxKit q u (Axiom.budget c hw + Padded.fixedRate W) R :=
  Axiom.kit c hw depth fixed hr h.records
end
end SIT.Sharp.Recast.Replay
