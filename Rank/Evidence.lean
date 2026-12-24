import Rank.PayLine

/-!
# The elementary invariant of the ordinary chronological proof pass
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {u v w f g a b c : A → T m} {i j k : A → m.X} {δ : Tok} {P Q : A → Prop} {D : Job m}


theorem members_elem (h : WD u) {r : A → T m → Prop}
    (e : m.E (fun x : A × m.X => r x.1 (text x.2))) :
    m.E (fun x => ∀ w : T m, has (u x) w → r x w) :=
  (WD.all h.size (r := fun x w => has (u x) w → r x w)
    ((h.lift.has (WD.text (Part.id m).snd.term)).imp e)).congr fun _ =>
      ⟨fun g w b => g w (member_size b) b,fun g w _ => g w⟩

namespace Job
variable (D : Job m)
theorem lines_elem (a : m.Dfn i) (g : WD u) : m.E (fun x => D.LinesNear (i x) (u x)) :=
  members_elem g (r := fun x w => Band D.r (i x) w)
    (band_elem (.const D.r) a.lift (WD.text (Part.id m).snd.term))

theorem copies_elem (a : WD u) (b : WD v) : m.E (fun x => D.Copies (u x) (v x)) :=
  members_elem a (r := fun x w => has (v x) (D.p.U w))
    (b.lift.has (D.p.U_elem (WD.text (Part.id m).snd.term)))

theorem ex_fee (a : m.Dfn i) {r : A → T m → Prop}
    (e : m.E (fun x : A × m.X => r x.1 (text x.2))) :
    m.E (fun x => ∃ w : T m, D.fee w ≤ i x ∧ r x w) :=
  (WD.ex a (r := fun x w => D.fee w ≤ i x ∧ r x w)
    ((((WD.text (Part.id _).snd.term).fee D).le a.lift).and e)).congr fun _ =>
      ⟨fun ⟨w,_,h⟩ => ⟨w,h⟩,fun ⟨w,h⟩ => ⟨w,(D.fee_le w).trans h.1,h⟩⟩

def Can (c : m.X) (w : T m) := ∃ v : T m,
  D.fee v ≤ size w * (c*D.unit) ∧ holds v ∧ D.Copies w v ∧ D.LinesNear c v

theorem can_elem (a : m.Dfn i) (g : WD u) : m.E (fun x => D.Can (i x) (u x)) := by
  unfold Can
  apply D.ex_fee (g.size.mul (a.mul (.const D.unit)))
  have t : WD (fun x : A × m.X => text x.2) := WD.text (Part.id m).snd.term
  exact t.holds.and ((D.copies_elem g.lift t).and (D.lines_elem a.lift t))

theorem can_induction (c : m.X) : m.E (fun n => ∀ w : T m,
    size w ≤ n → holds w → D.Can c w) := by
  apply WD.all (Part.id m).term
  have t : WD (fun x : m.X × m.X => text x.2) := WD.text (Part.id m).snd.term
  exact t.holds.imp (D.can_elem (.const c) t)

end Job

end
end Rank.Warp

