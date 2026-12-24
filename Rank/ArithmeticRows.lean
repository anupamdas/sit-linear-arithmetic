import Rank.ChainFacts

/-!
# Fixed arithmetic contexts and the defining equations of the numerals
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X} {F G : m.X → Fact m} {r' t' g : m.X → m.X}


open Sharp.Recast

theorem Sentence.succ (p : Light s g) (q : Light s r') :
    Sentence s (fun i _ τ => τ (r' i) = τ (g i)+1) := by
  apply (p.bind 0 (q.bind 1 (Display.basic (A := .atom (.succ 0 1)) trivial))).congr
  intro i _ d τ σ
  simp only [Str.sat,Str.atomic,set_self,set_other (by decide : 0 ≠ 1)]
  exact eq_comm

theorem Sentence.add (p : Light s g) (q : Light s r') (r : Light s t') :
    Sentence s (fun i _ τ => τ (t' i) = τ (g i)+τ (r' i)) := by
  apply (p.bind 0 (q.bind 1 (r.bind 2
    (Display.basic (A := .atom (.add 0 1 2)) trivial)))).congr
  intro i _ d τ σ
  simp only [Str.sat,Str.atomic,set_self,set_other (by decide : 0 ≠ 1),
    set_other (by decide : 0 ≠ 2),set_other (by decide : 1 ≠ 2)]
  exact eq_comm

theorem Sentence.mul (p : Light s g) (q : Light s r') (r : Light s t') :
    Sentence s (fun i _ τ => τ (t' i) = τ (g i)*τ (r' i)) := by
  apply (p.bind 0 (q.bind 1 (r.bind 2
    (Display.basic (A := .atom (.mul 0 1 2)) trivial)))).congr
  intro i _ d τ σ
  simp only [Str.sat,Str.atomic,set_self,set_other (by decide : 0 ≠ 1),
    set_other (by decide : 0 ≠ 2),set_other (by decide : 1 ≠ 2)]
  exact eq_comm

theorem Can.zero (h : Large s) : Can s (fun _ τ => τ 0 = 0) := by
  let a : Form m.X := .all 0 (.imp (.hole 0 0) (.atom (.zero 0)))
  have t : Told s (label s) a := by
    have l := label_letters h
    have y : Proof s (label s) (.imp (.atom (.zero 0)) (.atom (.zero 0))) :=
      l.modal.identity _
    have u := l.modal.gen 0 y
    change Brief s (al (letter m 0) (im (label s 0) (start m)))
    rw [label_eq (tiny_zero s).fits,number_zero]
    exact u
  exact Can.make (A := a) ⟨trivial,trivial⟩ t fun d τ σ x =>
    x (τ 0) (set_self ..)

theorem reflexive (h : Large s) (y : m.X) :
    Brief s (al (letter m 0) (im (label s y) (label s y))) := by
  have l := label_letters h
  have t := l.modal.identity (Form.hole y 0)
  have u := l.modal.gen 0 t
  exact u

theorem Can.push (h : Large s)
    {b : Bool} (t : label s y = Gap.push b (label s x)) :
    Can s (fun d τ => τ y = out d b (τ x)) := by
  let a : Form m.X := .all 0 (.imp (.hole y 0) (attach b x))
  have e : Told s (label s) a := by
    change Brief s (al (letter m 0) (im (label s y) (write (label s) (attach b x))))
    rw [show write (label s) (attach b x) = label s y from
      (attach_eq ..).trans t.symm]
    exact reflexive h y
  refine Can.make (A := a) ⟨trivial,attach_wf ..⟩ e ?_
  intro d τ σ v
  have u := v (τ y) (set_self ..)
  have w := (attach_sat d (pin τ) b x _ (x := τ x) (fun _ => Iff.rfl)).mp u
  rwa [set_self] at w

theorem Can.digit (h : Large s) (f : Fits s x) (nz : x ≠ 0) :
    Can s (fun d τ => τ x = out d (Gap.digit x) (τ (m.R.half x))) :=
  Can.push h (by rw [label_eq f,label_eq (f.mono (hle _)),number_ne nz])


end
end Rank.Gap

