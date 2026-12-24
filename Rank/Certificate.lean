import Rank.Singleton

/-!
# Proof of unique existence for each literal binary description
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {P Q : Type} {f : P → T m} {A B : Form P}


open Form Sharp.Recast

def oneFor (p : T m) : T m := write (fun _ : Unit => p) (point (hole ()))

abbrev ptr (i : ℕ) (p : T m) :=
  if i=0 then p else al (letter m 0) (im (Warp.std m (Form.eq 0 i)) p)

theorem slot (f : P → T m) (i : P) (j : ℕ) :
    write f (hole i j) = ptr j (f i) := by
  change ink f (insertAt i j) = _
  unfold insertAt Logic.atVar ptr
  split <;> rfl

theorem insert (f : P → T m) (A : Form P) (j : ℕ) :
    write f ((fol P).atVar 0 A j) = ptr j (write f A) := by
  unfold Logic.atVar ptr
  split <;> rfl

theorem point_eq (f : P → T m) (i : P) : write f (point (hole i)) = oneFor (f i) :=
  rfl

theorem pushed_eq (f : P → T m) (i : P) (b : Bool) :
    write f (point (pushed b i)) = oneFor (push b (f i)) := by
  rw [← attach_eq f i b]
  rfl

theorem write_form {f : P → T m} (e : ∀ i, Formed (f i)) (A : Form P) :
    Formed (write f A) := inkForm f e _

theorem one_form (h : Formed w) : Formed (oneFor w) :=
  write_form (f := fun _ : Unit => w) (fun _ => h) (point (hole ()))

theorem one_elem {D : Type} [Variables m D] [Boxed m D] {u : D → T m} (e : WD u) :
    WD (fun x => oneFor (u x)) := by
  change WD (fun x => ng (im (ng (al (letter m 0) (ng (u x)))) (ng
    (al (letter m 0) (al (letter m 1) (im (u x) (im
      (al (letter m 0) (im (Warp.std m (Form.eq 0 1)) (u x))) (Warp.std m (Form.eq 0 1)))))))))
  unfold im ng al
  words_elem

theorem point_step (l : Large s) (h : Tiny s (size w)) (p : Formed w) (u : Vac s w)
    (b : Bool) : Brief s (im (oneFor w) (oneFor (push b w))) := by
  let f : Unit → T m := fun _ => w
  have a : Letters s f := ⟨⟨l,fun _ => h,fun _ => p⟩,fun _ => u⟩
  have z : Told s f (imp (point (hole ())) (point (pushed b ()))) := by
    refine a.validity ⟨point_wf (fun _ => trivial),point_wf (pushed_wf b ())⟩ ?_
    intro d U σ e
    obtain ⟨x,y⟩ := (hole_sat d.M U σ ()).mp e
    exact (point_sat d.M U σ (fun z => z=out d b x) (pushed_sat d U b () y)).mpr
      ⟨_,fun _ => Iff.rfl⟩
  change Brief s (im (oneFor w) (write f (point (pushed b ())))) at z
  rwa [pushed_eq] at z

theorem start_point (h : Large s) : Brief s (oneFor (start m)) := by
  let f : Unit → T m := fun _ => start m
  have u : Batch s f := ⟨h,fun _ => tiny_literal h _,fun _ => start_form _⟩
  have l : Letters s f := ⟨u,fun _ i g => u.modal.atomVac (.zero 0) i (by simp [Atom.vars,g])⟩
  let c : ℕ → Form Unit := (fol Unit).atVar 0 (.atom (.zero 0))
  have w : ∀ i, (c i).WF := by
    intro i; unfold c Logic.atVar; split
    · trivial
    exact ⟨trivial,trivial⟩
  change Told s f (point c)
  refine l.validity (point_wf w) ?_
  intro d U σ
  apply (point_sat d.M U σ (fun x => x=d.O.zero) ?_).mpr
  · exact ⟨d.O.zero, fun _ => Iff.rfl⟩
  intro τ i
  unfold c Logic.atVar
  split
  · next e => rw [e]; rfl
  · next e =>
    simp only [fol,Aux.sat,Form.eq,Str.atomic,set_self,set_other e]
    change (∀ z, z = τ i → z = d.O.zero) ↔ _
    simp

theorem certified (h : Large s) (a : Fits s n) : Brief s (oneFor (number n)) := by
  refine Brief.binary (f := fun x => oneFor (number x)) h a
    (one_elem (numerals (Part.id m).term)) (fun _ _ => one_form (number_form _)) ?_ ?_
  · dsimp only; rw [number_zero]; exact start_point h
  intro i e z
  dsimp only; rw [number_ne z]
  have l := a.mono ((hle _).trans e)
  exact point_step h (number_tiny h l) (number_form _) (number_vac h l) _


end
end Rank.Gap

