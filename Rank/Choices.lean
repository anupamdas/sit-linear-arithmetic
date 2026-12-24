import Rank.Frame

/-!
# A bounded search over the eleven possible formula heads
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {u v w f g a b c : A → T m} {i j k : A → m.X} {δ : Tok} {P Q : A → Prop}


open Sharp.Grammar

theorem fits_elem (d : SortOf) (g : WD u) :
    m.E (fun x => d.fits (u x)) := by
  cases d
  · exact g.name
  · exact g.formed
  · exact g.eq (.fixed _)

omit [Engine.Wide m] in
theorem tag_some {P : A → Tok → Prop} (L : List Tok) (e : ∀ d, m.E (fun x => P x d)) :
    m.E (fun x => ∃ d ∈ L, P x d) := by
  induction L with
  | nil =>
    simp only [List.not_mem_nil,false_and,exists_false]
    exact (Scan.prop _).elem
  | cons d l ih =>
    refine ((e d).or ih).congr fun x => ?_
    constructor
    · rintro (a|⟨t,w,h⟩)
      · exact ⟨d,List.mem_cons_self,a⟩
      exact ⟨t,List.mem_cons_of_mem _ w,h⟩
    rintro ⟨t,w,h⟩
    rcases List.mem_cons.mp w with rfl|b
    · exact .inl h
    exact .inr ⟨_,b,h⟩

abbrev Layers (A : Type) (m : Engine) := ((A × m.X) × m.X) × m.X
abbrev triple (d : Tok) (z : Layers A m) : Frame m :=
  ⟨d,text z.1.1.2,text z.1.2,text z.2⟩

theorem frame_some (g : WD u) {P : A → Frame m → Prop}
    (e : ∀ d, m.E (fun z : Layers A m => P z.1.1.1 (triple d z))) :
    m.E (fun x => ∃ q : Frame m, q.Valid ∧ q.print = u x ∧ P x q) := by
  let S := fun (x : A) d a b c =>
    (Frame.fst d).fits a ∧ (Frame.snd d).fits b ∧ (Frame.thd d).fits c ∧
      (Frame.mk d a b c).print = u x ∧ P x ⟨d,a,b,c⟩
  have q : m.E (fun x => ∃ d ∈ formTags, ∃ a, size a ≤ size (u x) ∧
      ∃ b, size b ≤ size (u x) ∧ ∃ c, size c ≤ size (u x) ∧ S x d a b c) := by
    apply tag_some
    intro d
    apply WD.ex g.size
    apply WD.ex g.size.lift
    apply WD.ex g.size.lift.lift
    unfold S
    have a1 : WD (fun z : Layers A m => text z.1.1.2) := WD.text ((Part.id m).snd.term.lift.lift)
    have a2 : WD (fun z : Layers A m => text z.1.2) := WD.text ((Part.id m).snd.term.lift)
    have a3 : WD (fun z : Layers A m => text z.2) := WD.text ((Part.id m).snd.term)
    exact (fits_elem _ a1).and ((fits_elem _ a2).and ((fits_elem _ a3).and
      ((((WD.fixed (tok m d)).cat (a1.cat (a2.cat a3))).eq g.lift.lift.lift).and (e d))))
  refine q.congr fun x => ?_
  constructor
  · rintro ⟨d,h,a,_,b,_,c,_,fa,fb,fc,l,t⟩
    exact ⟨⟨d,a,b,c⟩,⟨h,fa,fb,fc⟩,l,t⟩
  rintro ⟨f,⟨h,fa,fb,fc⟩,l,t⟩
  obtain ⟨a,b,c⟩ := f.parts
  rw [l] at a b c
  exact ⟨_,h,_,a.le,_,b.le,_,c.le,fa,fb,fc,l,t⟩


end
end Rank.Warp

