import Rank.Predecessor

/-!
# A proof extension at any justified line, with no external premise
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


namespace Job
variable {v u : T m}

theorem pay_mp (a : D.Copies v u) (d : holds v) (g : holds u) (q : size v ≤ D.n)
    (b : Formed x) (l : size x ≤ D.n) (h : has v y) (e : has v (im y x)) :
    ∃ w, D.Added u w ∧ has w (D.p.U x) := by
  have t := member_form d h
  have r := (member_size h).trans q
  have k := D.translated b l
  have f := bridge_mp (D := D) t b r l
  obtain ⟨u',z,b'⟩ := f.forward.add g
  obtain ⟨o,m1⟩ := z.mp f.right b' (z.keep (a _ e))
  obtain ⟨s,m2⟩ := o.mp k (conclusion m1) (o.keep (a _ h))
  exact ⟨_,s,conclusion m2⟩

theorem pay_gen (a : D.Copies v u) (d : holds v) (g : holds u) (q : size v ≤ D.n)
    (b : x.isName) (l : size x ≤ D.n) (h : has v y) :
    ∃ w, D.Added u w ∧ has w (D.p.U (al x y)) := by
  have t := member_form d h
  have r := (member_size h).trans q
  have f := bridge_gen (D := D) b t l r
  obtain ⟨u',z,b'⟩ := f.backward.add g
  obtain ⟨o,m1⟩ := z.gen (D.renamed b l) (D.translated t r) (z.keep (a _ h))
  have m2 : has (snoc u' (al (D.p.rename x) (D.p.U y)))
      (im (al (D.p.rename x) (D.p.U y)) (D.p.U (al x y))) :=
    (S0 m).member_left ((S0 m).member_left b')
  obtain ⟨s,m3⟩ := o.mp f.left m2 (conclusion m1)
  exact ⟨_,s,conclusion m3⟩

theorem pay_line (r : Room D.p) (a : D.Copies v u) (d : holds v) (g : holds u)
    (q : size v ≤ D.n) (l : size x ≤ D.n) (h : (S0 m).ok (lab m) v x) :
    ∃ w, D.Added u w ∧ has w (D.p.U x) := by
  rcases h with ⟨b,h|⟨y,t,e⟩|⟨s,y,t,e,rfl⟩⟩
  · exact (paid_ax r h l).add g
  · exact pay_mp a d g q b l t e
  change size (al s y) ≤ D.n at l
  rw [al,cat,cat] at l
  exact pay_gen a d g q t (le_self_add.trans (le_add_self.trans l)) e

end Job

end
end Rank.Warp

