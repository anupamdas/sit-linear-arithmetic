import Rank.TextBase

/-!
# Bounded arithmetic graphs for word operations
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {u v w f g a b c : A → T m} {i j k : A → m.X} {δ : Tok} {P Q : A → Prop}


def WD {A : Type} [Variables m A] [Boxed m A] (u : A → T m) :=
  m.Dfn (fun x => (u x).code)

theorem WD.fixed (w : T m) : WD (fun _ : A => w) := Dfn.const _
theorem WD.lift (h : WD u) : WD (fun x : A × B => u x.1) := Dfn.lift h

theorem WD.eq (h : WD u) (l : WD v) : m.E (fun x => u x = v x) :=
  (Dfn.eq h l).congr fun _ => eqcode.symm

theorem WD.code (h : WD u) : m.Dfn (fun x => (u x).code) := h

theorem coded_elem (d : m.Dfn i) : m.E (fun x => coded (i x)) := by
  simp only [text_coded]
  elem_arith

theorem WD.text (d : m.Dfn i) : WD (fun x => Warp.text (i x)) := by
  classical
  have g : (fun x => (Warp.text (i x)).code) =
      (fun x => if coded (i x) then i x else (nil m).code) := by
    funext x
    by_cases h : coded (i x)
    · rw [if_pos h,read_text h]
    rw [if_neg h,Warp.text,dif_neg h]
  unfold WD
  rw [g]
  exact Dfn.split (coded_elem d) d (.const _)

theorem WD.size (h : WD u) : m.Dfn (fun x => Print.size (u x)) := by
  apply Dfn.of_graph
  · obtain hh := h.code
    intro b; obtain ⟨v,e⟩ := hh.estimate b
    exact ⟨v,fun x c => (size_code _).trans (e x c)⟩
  have p := (h.code.len.lift (B := m.X)).eq
    (((Dfn.const 4).mul (Part.id m).snd.term).add (Dfn.const 1))
  exact p.congr fun x => by
    rw [word_len]
    constructor <;> intro z <;> counting

theorem WD.scale (h : WD u) : m.Dfn (fun x => (u x).scale) := by
  have e : (fun x => (u x).scale) = fun x => twoPow (4*Print.size (u x)) := by
    funext x
    obtain ⟨v,b,g⟩ := word_edge (u x)
    rw [g,twoPow,(last2_spec ..).mpr b]
  rw [e]
  exact ((Dfn.const _).mul h.size).twoPow

theorem WD.raw (h : WD u) : m.Dfn (fun x => (u x).raw) := by
  have e : (fun x => (u x).raw) = fun x => cutSub (u x).code (u x).scale := by
    funext x
    exact ((cutSub_spec ..).mpr (.inl (word_code _).symm)).symm
  rw [e]
  exact h.code.cutSub h.scale

theorem cat_eq (u v : T m) :
    (u ⋄ v).code = (u.raw : m.X) + (u.scale : m.X) * (v.code : m.X) := by
  have e := FragWord.Word.cat_code (W0 m).ind u v
  unfold RingOps.block at e
  simpa only [W0,Print.add,Print.mul] using e

theorem WD.cat (h : WD u) (g : WD v) : WD (fun x => u x ⋄ v x) := by
  unfold WD
  rw [show (fun x => (u x ⋄ v x).code) = fun x => ((u x).raw : m.X) + ((u x).scale : m.X) * ((v x).code : m.X) from funext fun x => cat_eq (u x) (v x)]
  exact h.raw.add (h.scale.mul g.code)


end
end Rank.Warp

