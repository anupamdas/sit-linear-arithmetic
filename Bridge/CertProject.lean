import Bridge.CertComparisons
import Bridge.NameProject

/-!
# Emitting the three immediate name projections

The ordinary name proofs are already present in the prefix. Each
operand is either a formula and costs nothing here, or a name and
gets its projection. Empty and duplicate slots are harmless.
-/
namespace SIT.Sharp.Recast.CertTape.Local
variable [View]
open Words
open Recast.Names (Request Answered Answers Index wrappedWord)
open Node.Plain (J)
open Node.Projection (Tool)
noncomputable section
variable {m : World} {p B q x y w v : m.R.Word} {d : Nat} {W : List Nat}
    {u : Build.Data p d W} {t : Tok} {j : J} {a f : Triple m} {P : Tool W}

theorem project_args (tool : Tool W) (g : Recast.Good q) (x y : m.R.Word)
    (a : u.name x (wrappedWord W y))
    (plain : ∀ {v}, u.name x v → m.stream.member q (Names.certificate (Names.truth (x = m.R.word [.v])) v))
    (answers : ∀ i ∈ [1,2,3,4], m.O.le (m.h.size (m.R.word (varWord i))) (m.h.size x) →
      Answered u (x,m.R.word (varWord i)) q) :
    Recast.Good (q ⋄ tool.project x y) ∧ Projected u x (q ⋄ tool.project x y) := by
  apply tool.project_ok a g (plain a)
  intro i hi ne le
  apply separations a answers i hi ne
  rw [size_word,varWord_length,varLen]
  exact le

def piece (P : Tool W) (t : Tok) (a f : Triple m) (j : J) :=
  if kind t j then m.stream.empty else P.project (a j) (f j)

def group (P : Tool W) (t : Tok) (a f : Triple m) :=
  piece P t a f 0 ⋄ piece P t a f 1 ⋄ piece P t a f 2

def Projects (P : Tool W) (u : Build.Data p d W) (B w : m.R.Word) :=
  (∃ t a f, Args u B t a f ∧ w = group P t a f) ∨
    ((¬ ∃ t a f, Args u B t a f) ∧ w = m.stream.empty)

theorem Projects.exist (P : Tool W) (u : Build.Data p d W) (B : m.R.Word) :
    ∃ w, Projects P u B w := by
  by_cases e : ∃ t a f, Args u B t a f
  · obtain ⟨t,a,f,h⟩ := e
    exact ⟨_,.inl ⟨t,a,f,h,rfl⟩⟩
  exact ⟨_,.inr ⟨e,rfl⟩⟩

theorem Projects.single (h : Projects P u B w) (g : Projects P u B v) : w=v := by
  rcases h with ⟨t,a,f,h,rfl⟩|⟨n,rfl⟩ <;> rcases g with ⟨s,b,g,k,rfl⟩|⟨o,rfl⟩
  · obtain ⟨rfl,rfl,rfl⟩ := h.unique k
    rfl
  · exact (o ⟨_,_,_,h⟩).elim
  · exact (n ⟨_,_,_,k⟩).elim
  · rfl

theorem Args.run_piece (P : Tool W) (h : Args u B t a f)
    (hq : Recast.Good q) (answers : Answers u jobList (task u) B q) (j : J) :
    Recast.Good (q ⋄ piece P t a f j) ∧
      (kind t j = false → Projected u (a j) (q ⋄ piece P t a f j)) := by
  cases e : kind t j with
  | true =>
    simp only [piece,e,if_true,rightId]
    exact ⟨hq,fun k => by contradiction⟩
  | false =>
    have g := h.2.2.2 j
    rw [e] at g
    have k := h.answerZero e answers
    have b := project_args P hq (a j) (f j) (u := u) g.2 (fun l => k.left l)
      (fun _ hi le => h.answer e answers (List.mem_cons_of_mem _ hi) le)
    simp only [piece,e,Bool.false_eq_true,if_false]
    exact ⟨b.1,fun _ => b.2⟩

theorem Projects.run (h : Projects P u B w) (hq : Recast.Good q)
    (answers : Answers u jobList (task u) B q) :
    Recast.Good (q ⋄ w) ∧ ReadyNames u B (q ⋄ w) := by
  rcases h with ⟨t,a,f,h,rfl⟩|⟨n,rfl⟩
  · obtain ⟨g0,k0⟩ := h.run_piece P hq answers 0
    have a0 := Names.Answers.stable (u := u) ((Pref.refl _).extend (piece P t a f 0)) answers
    obtain ⟨g1,k1⟩ := h.run_piece P g0 a0 1
    have a1 := Names.Answers.stable (u := u) ((Pref.refl _).extend (piece P t a f 1)) a0
    obtain ⟨g2,k2⟩ := h.run_piece P g1 a1 2
    rw [group,← assoc,← assoc]
    refine ⟨g2,?_⟩
    intro s b l hs j e v hv i hi vi
    obtain ⟨rfl,rfl,rfl⟩ := h.unique hs
    rcases ix j with rfl|rfl|rfl
    · exact m.stream.member_left (m.stream.member_left (k0 e hv i hi vi))
    · exact m.stream.member_left (k1 e hv i hi vi)
    exact k2 e hv i hi vi
  rw [rightId]
  exact ⟨hq,fun t a f e => (n ⟨t,a,f,e⟩).elim⟩

end
end SIT.Sharp.Recast.CertTape.Local
