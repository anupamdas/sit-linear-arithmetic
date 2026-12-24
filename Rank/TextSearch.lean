import Rank.TextTests

/-!
# Bounded quantification over ordinary words
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {u v w f g a b c : A → T m} {i j k : A → m.X} {δ : Tok} {P Q : A → Prop}


theorem WD.ex (h : m.Dfn i) {r : A → T m → Prop}
    (e : m.E (fun x : A × m.X => r x.1 (Warp.text x.2))) :
    m.E (fun x => ∃ w : T m, Print.size w ≤ i x ∧ r x w) := by
  have t : m.Dfn (fun x => twoPow (4*i x+1)) :=
    (((Dfn.const _).mul h).add (Dfn.const _)).twoPow
  refine (t.ex (r := fun x y => Print.size (Warp.text y) ≤ i x ∧ r x (Warp.text y))
    ((((WD.text (Part.id _).snd.term).size).le h.lift).and e)).congr fun x => ?_
  constructor
  · exact fun ⟨y,_,q⟩ => ⟨_,q⟩
  rintro ⟨w,a,b⟩
  refine ⟨w.code, (code_below w).le.trans (twoPow_mono ?_),by rwa [as_text,and_iff_right a]⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_left a (nn 4)) _

theorem WD.all (h : m.Dfn i) {r : A → T m → Prop}
    (e : m.E (fun x : A × m.X => r x.1 (Warp.text x.2))) :
    m.E (fun x => ∀ w : T m, Print.size w ≤ i x → r x w) :=
  (WD.ex h (r := fun x y => ¬r x y) e.neg).neg.congr (fun _ => by simp)

theorem WD.split (p : m.E P) [d : DecidablePred P] (h : WD u) (k : WD v) :
    WD (fun x => if P x then u x else v x) := by
  have f := Dfn.split p h.code k.code
  unfold WD
  simpa only [apply_ite] using f

theorem WD.of_graph (h : m.Dfn i) (b : ∀ x, Print.size (u x) ≤ i x)
    (d : m.E (fun x : A × m.X => u x.1 = Warp.text x.2)) : WD u := by
  apply Dfn.of_graph
  · intro a
    obtain ⟨v,k⟩ := h.estimate a
    exact ⟨twoPow (4*v+1),fun x c => (code_below _).le.trans (twoPow_mono
      (add_le_add_right (mul_le_mul_of_nonneg_left ((b x).trans (k x c)) (nn 4)) _))⟩
  exact ((coded_elem (Part.id _).snd.term).and d).congr fun x =>
    ⟨fun ⟨z,q⟩ => (eqcode.mp q).trans (read_text z),fun q =>
      ⟨⟨_,q⟩,eqcode.mpr (q.trans (read_text ⟨_,q⟩).symm)⟩⟩

macro "words_elem" : tactic => `(tactic|
  (repeat' first
    | assumption
    | exact WD.fixed _
    | exact Dfn.const _
    | exact (Scan.prop _).elem
    | apply WD.holds
    | apply WD.accept
    | apply WD.has
    | apply WD.legal
    | apply WD.guard
    | apply WD.name
    | apply WD.formed
    | apply E.and
    | apply E.or
    | apply E.iff
    | apply E.neg
    | apply E.imp
    | apply WD.eq
    | apply WD.ex
    | apply WD.all
    | apply WD.cat
    | apply WD.text
    | apply WD.size
    | apply WD.scale
    | apply WD.raw
    | apply WD.code
    | apply Dfn.bit
    | apply Dfn.lt
    | apply Dfn.le
    | apply Dfn.eq
    | apply Dfn.twoPow
    | apply Dfn.cutSub
    | apply Dfn.quot
    | apply Dfn.len
    | apply Dfn.half
    | apply Dfn.msp
    | apply Dfn.add
    | apply Dfn.mul
    | apply Dfn.ex
    | apply Dfn.all
    | apply Dfn.ex_lt
    | apply Dfn.all_lt
    | (apply Part.term; part_only)
    | apply WD.lift
    | apply Dfn.lift
    | apply E.lift))

example {c : T m} : m.E (fun x => ∀ z : T m, size z ≤ x → ∃ w : T m,
    size w ≤ size z+x ∧ holds w ∧ has w (z ⋄ c) ∧ w ≠ c ∧ w.isName) := by words_elem


end
end Rank.Warp

