import SIT.SharpNameCost
import SIT.SharpNodeInputs
import SIT.SharpCertLocal

/-! # Fixed short separations and the single-name projection program -/
namespace SIT.Sharp.Node.Projection
open Semantics Form Words FragModal FragDef
open Syntax (printed Works block Good labels)
open Names (wrappedWord Fits)
noncomputable section
variable {m : World} {W : List Nat} {q x y p : m.R.Word} {d : Nat}
    {u : Build.Data p d W} {i j : Nat}

def literals (W : List Nat) (i j : Nat) := all 0 (imp (ref W i) (neg (ref W j)))

theorem diff (hw : 0 ∉ W) (h : i ≠ j) : T0.Proves (literals W i j) := by
  refine (World.equivalent (A:=literals W i j)
    ⟨(describes_ref hw i).1,(describes_ref hw j).1⟩).mpr ?_
  intro m σ v a b
  have e := (((describes_ref hw i).2 m _).mp a).symm.trans (((describes_ref hw j).2 m _).mp b)
  have t := FragWord.Word.code_inj m.ind e
  have g := Names.Index.standard m i
  rw [t] at g
  exact h (m.R.inj (g.unique (Names.Index.standard m j)))

theorem diff_word (m : World) (W : List Nat) (i j : Nat) :
    Names.separated (m.R.word (word (ref W i))) (m.R.word (word (ref W j))) =
      m.R.word (word (literals W i j)) := by
  change m.R.word [.all] ⋄ m.R.word (varWord 0) ⋄ m.R.word [.imp] ⋄
    m.R.word (word (ref W i)) ⋄ m.R.word [.neg] ⋄ m.R.word (word (ref W j)) = _
  simp only [literals,word]
  symm
  rw [MatrixScan.cons_eq m .all, MatrixScan.append_eq m (varWord 0), MatrixScan.cons_eq m .imp,
    MatrixScan.append_eq, MatrixScan.cons_eq m .neg]

def tests := [1,2,3,4]
def smallSet := ((List.range 4).flatMap (fun i => tests.map (fun j => (i,j)))).filter (fun p => p.1 != p.2)

def Batch (W : List Nat) (xs : List (Nat × Nat)) (ds : List F) :=
  ∀ (m : World) (q y : m.R.Word), Good q → (Syntax.exam m).form y →
    Good (q ⋄ block (fun _ => y) ds) ∧ ∀ t ∈ xs,
      m.stream.member (q ⋄ block (fun _ => y) ds) (m.R.word (word (literals W t.1 t.2)))

theorem batch (hw : 0 ∉ W) (xs : List (Nat × Nat)) (ne : ∀ t ∈ xs, t.1 ≠ t.2) :
    ∃ ds, Batch W xs ds := by
  induction xs with
  | nil =>
    refine ⟨[],fun m q y h _ => ⟨?_,by simp⟩⟩
    exact (rightId q).symm ▸ h
  | cons t xs ih =>
    obtain ⟨a,ha⟩ := Names.fixed (diff hw (ne t (by simp)))
    obtain ⟨b,hb⟩ := ih (fun v h => ne v (List.mem_cons_of_mem _ h))
    refine ⟨a ++ b,?_⟩
    intro m q y h hy
    have r := ha m q (fun _ => y) h (fun _ => hy) (fun _ => hy.1.1.clean) (by simp)
    rw [printed,Model.print_embed] at r
    have s := hb m _ y r.1 hy
    rw [Syntax.block_append,← assoc]
    refine ⟨s.1,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|g
    · exact m.stream.member_left (m.stream.accept_member _ r)
    · exact s.2 _ g

structure Tool (W : List Nat) extends Programs W where
  short : List F
  short_ok : Batch W smallSet short

namespace Tool
variable (P : Tool W)

theorem make (hw : 0 ∉ W) (prog : Programs W) : Nonempty (Tool W) := by
  obtain ⟨ds,h⟩ := batch hw smallSet (fun t ht => bne_iff_ne.mp (List.mem_filter.mp ht).2)
  exact ⟨⟨prog,ds,h⟩⟩

theorem ready : Ready (fun W => Nonempty (Tool W)) := by
  obtain ⟨xs,h⟩ := Projection.ready
  refine ⟨xs,fun W hw l => ?_⟩
  obtain ⟨prog⟩ := h W hw l
  exact make hw prog

def body (W : List Nat) : SIT.Names.Graph → Fm
  | .zero => FragName.Templates.initialBody
  | .digit b a => ex 2 (conj (FragName.digit b)
      (FragName.Templates.atArg (FragName.Templates.desc W a) 2))

theorem body_eq (W : List Nat) (a : SIT.Names.Graph) :
    FragName.Templates.wrapped W (body W a) = FragName.Templates.desc W a := by
  cases a <;> rfl

def lit (m : World) (W : List Nat) (j : Nat) := m.R.word (word (body W (SIT.Names.encode j)))

theorem lit_eq (m : World) (W : List Nat) (j : Nat) :
    wrappedWord W (lit m W j) = m.R.word (word (ref W j)) := by
  rw [ref,← body_eq,FragName.Templates.word_wrap]
  exact (FragWord.word_append m.R m.ind _ _).symm

theorem lit_form (m : World) (W : List Nat) (j : Nat) : (Syntax.exam m).form (lit m W j) :=
  ((Syntax.closed m).form (m.R.word_code _)).mpr ⟨_,rfl⟩

def guard (x : m.R.Word) (j : Nat) := x ≠ m.R.word (varWord j)
def allGuard (x : m.R.Word) (k : Field) := ∀ j ∈ forbidden k, guard x j

open scoped Classical in
def deny (x y : m.R.Word) (j : Nat) :=
  if guard x j then block (fun _ => y) (P.introRows j) ⋄
      block (Names.args y (lit m W j)) (P.denyRows j)
  else m.stream.empty

open scoped Classical in
def lift (x y : m.R.Word) (k : Field) :=
  if allGuard x k then block (fun _ => y) (P.rows k (Names.truth (x=m.R.word [.v])))
  else m.stream.empty

def series {α : Type} (g : α → m.R.Word) : List α → m.R.Word
  | [] => m.stream.empty
  | j::js => g j ⋄ series g js

def project (x y : m.R.Word) :=
  block (fun _ => y) P.short ⋄ series (P.deny x y) tests ⋄ series (P.lift x y) requests

def Supplied (W : List Nat) (x y q : m.R.Word) :=
  ∀ j ∈ tests, x ≠ m.R.word (varWord j) →
    m.stream.member q (Names.separated (wrappedWord W y) (m.R.word (word (ref W j))))

end Tool
end
end SIT.Sharp.Node.Projection
