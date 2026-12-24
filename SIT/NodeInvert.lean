import SIT.NodeRules
import SIT.CertDef
import SIT.BodyRead

/-!
# Inverting selected certificate obligations in arbitrary models

The sort premises are supplied by the argument records in a layout
node. They locate the actual boundaries in the printed argument word.
-/
namespace SIT.NodeCert
open Semantics Scan Words MatrixScan
open Scan.Grammar (counts slots)
open BodyPass.Layout (Kind)
open Param (Model)
variable {m : Model} {s : Mode} {d : Tok} {a b c : m.R.Word} {i j k : Bool}

theorem Typed.selected (h : Typed s m a) : Selected a (test s) := by
  cases s
  · exact .inl rfl
  · exact .inr (.inl ⟨h.2.1 rfl,rfl⟩)
  · exact .inr (.inr ⟨h.2.2 rfl,rfl⟩)

theorem selected_iff {F : Fm} (h : counts.form m a) :
    Selected a F ↔ ∃ s, Typed s m a ∧ F = test s := by
  constructor
  · rintro (rfl|⟨ha,rfl⟩|⟨ha,rfl⟩)
    · exact ⟨.plain,⟨h,by simp⟩,rfl⟩
    · exact ⟨.bounded,⟨h,fun _ => ha,by simp⟩,rfl⟩
    · exact ⟨.absent,⟨h,by simp,fun _ => ha⟩,rfl⟩
  · rintro ⟨s,ht,rfl⟩
    exact ht.selected

theorem Typed.invert {P Q : Prop} (h : Typed s m a) (l : Laws a P Q) :
    (s = .bounded → P) ∧ (s = .absent → Q) :=
  ⟨fun e => l.bound_iff.mp (h.2.1 e),fun e => l.absent_iff.mp (h.2.2 e)⟩

theorem Typed.inv1 (h : Typed s m (m.R.word [d] ⋄ a)) (e : slots d = [i])
    (ha : Kind counts m i a) :
    (if i then formulaClass s else variableClass s).check m a := by
  cases d <;> simp only [slots,List.cons.injEq,and_false,reduceCtorEq] at e <;>
    first | contradiction | obtain ⟨rfl,_⟩ := e
  case neg =>
    have f : counts.form m a := ha
    exact ⟨f,h.invert f.scan.neg⟩
  case zero => exact ⟨ha,(h.invert (Laws.zero ha)).2⟩

theorem Typed.inv2 (h : Typed s m (m.R.word [d] ⋄ a ⋄ b)) (e : slots d = [i,j])
    (ha : Kind counts m i a) (hb : Kind counts m j b) :
    (if i then formulaClass s else variableClass s).check m a ∧
    (if j then formulaClass s else variableClass s).check m b ∧
    (s = .bounded → d ≠ .all) := by
  cases d <;> simp only [slots,List.cons.injEq,reduceCtorEq,and_false] at e <;>
    first | contradiction | obtain ⟨rfl,rfl,_⟩ := e
  case eq | succ | le =>
    have f : a.isName := ha
    have g : b.isName := hb
    have nh : s = .absent → a ≠ m.R.word (varWord 1) ∧ b ≠ m.R.word (varWord 1) := by
      first | exact (h.invert (Laws.eq f g)).2
            | exact (h.invert (Laws.succ f g)).2
            | exact (h.invert (Laws.le f g)).2
    exact ⟨⟨f,fun e => (nh e).1⟩,⟨g,fun e => (nh e).2⟩,by simp⟩
  case imp | iff =>
    have f : counts.form m a := ha
    have g : counts.form m b := hb
    have ih : (s = .bounded → Bounded a ∧ Bounded b) ∧
        (s = .absent → Absent a ∧ Absent b) := by
      first | exact h.invert (Laws.imp f.scan g.scan)
            | exact h.invert (Laws.iff f.scan g.scan)
    exact ⟨⟨f,fun e => (ih.1 e).1,fun e => (ih.2 e).1⟩,
      ⟨g,fun e => (ih.1 e).2,fun e => (ih.2 e).2⟩,by simp⟩
  case all =>
    have f : a.isName := ha
    have g : counts.form m b := hb
    have ih := h.invert (Laws.all f g.scan)
    exact ⟨⟨f,fun e => (ih.2 e).1⟩,
      ⟨g,fun e => (ih.1 e).elim,fun e => (ih.2 e).2⟩,fun e => (ih.1 e).elim⟩

theorem Typed.inv3 (h : Typed s m (m.R.word [d] ⋄ a ⋄ b ⋄ c)) (e : slots d = [i,j,k])
    (ha : Kind counts m i a) (hb : Kind counts m j b) (hc : Kind counts m k c) :
    (if i then formulaClass s else variableClass s).check m a ∧
    (if j then formulaClass s else variableClass s).check m b ∧
    (if k then formulaClass s else variableClass s).check m c ∧
    (s = .bounded → d = .bd → a ≠ b) := by
  cases d <;> simp only [slots,List.cons.injEq,reduceCtorEq,and_false] at e <;>
    first | contradiction | obtain ⟨rfl,rfl,rfl,_⟩ := e
  case add | mul =>
    have f : a.isName := ha
    have g : b.isName := hb
    have l : c.isName := hc
    have nh : s = .absent → a ≠ m.R.word (varWord 1) ∧ b ≠ m.R.word (varWord 1) ∧
        c ≠ m.R.word (varWord 1) := by
      rw [← assoc a b c] at h
      first | exact (h.invert (Laws.add f g l)).2
            | exact (h.invert (Laws.mul f g l)).2
    exact ⟨⟨f,fun e => (nh e).1⟩,⟨g,fun e => (nh e).2.1⟩,⟨l,fun e => (nh e).2.2⟩,by simp⟩
  case bd =>
    have f : a.isName := ha
    have g : b.isName := hb
    have l : counts.form m c := hc
    rw [← assoc a b c] at h
    have ih := h.invert (Laws.bd f g l.scan)
    exact ⟨⟨f,fun e => (ih.2 e).1⟩,⟨g,fun e => (ih.2 e).2.1⟩,
      ⟨l,fun e => (ih.1 e).2,fun e => (ih.2 e).2.2⟩,fun e _ => (ih.1 e).1⟩

end SIT.NodeCert
