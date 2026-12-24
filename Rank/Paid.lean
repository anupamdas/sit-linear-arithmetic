import Rank.Cash

/-!
# The ordinary axiom, modus ponens and generalization constructors with costs
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


namespace Job
open Sharp.Grammar

def Paid (D : Job m) (x : T m) := ∃ w, proves w x ∧ D.Funded w

theorem Fine.imp (a : D.Fine x) (b : D.Fine y) : D.Fine (im x y) :=
  ⟨tallies.form_imp a.1 b.1,(D.cheap_tok .imp).join (a.2.join b.2)⟩
theorem Fine.bi (a : D.Fine x) (b : D.Fine y) : D.Fine (Warp.bi x y) :=
  ⟨tallies.form_iff_tag a.1 b.1,(D.cheap_tok .iff).join (a.2.join b.2)⟩
theorem Fine.neg (a : D.Fine x) : D.Fine (ng x) :=
  ⟨tallies.form_neg a.1,(D.cheap_tok .neg).join a.2⟩
theorem Fine.all (a : D.Fine x) (b : D.Name y) : D.Fine (al y x) :=
  ⟨tallies.form_all b.1 a.1,(D.cheap_tok .all).join (b.2.join a.2)⟩
theorem Fine.bd (a : D.Fine x) (b : D.Name y) (c : D.Name z) : D.Fine (Warp.bd y z x) :=
  ⟨tallies.form_bd b.1 c.1 a.1,(D.cheap_tok .bd).join (b.2.join (c.2.join a.2))⟩
theorem Name.zero (a : D.Name x) : D.Fine (ze x) :=
  ⟨tallies.form_zero a.1,(D.cheap_tok .zero).join a.2⟩
theorem Name.eq (a : D.Name x) (b : D.Name y) : D.Fine (eqw x y) :=
  ⟨tallies.form_eq a.1 b.1,(D.cheap_tok .eq).join (a.2.join b.2)⟩

theorem Paid.ax (a : D.Fine x) (g : (lab m).ax x) : D.Paid x :=
  ⟨line x,(S0 m).accept_ax (lab m) a.1 a.1.1.1.clean g,.single a.2 a.1.1.1.clean⟩

theorem Paid.fine (a : D.Paid x) : D.Fine x := by
  obtain ⟨w,h,g⟩ := a
  obtain ⟨r,e⟩ := (S0 m).accept_member (lab m) h
  exact ⟨(h.1.2 r x e).1,g.member ⟨r,e⟩⟩

theorem Paid.mp (a : D.Paid (im x y)) (b : D.Paid x) (f : D.Fine y) : D.Paid y := by
  obtain ⟨u,h,g⟩ := a
  obtain ⟨v,k,e⟩ := b
  exact ⟨snoc (u ⋄ v) y,(S0 m).accept_mp (lab m) (u := x) h k f.1 f.1.1.1.clean,
    (g.append e h.1.1).snoc f.2 (join_holds h.1 k.1).1 f.1.1.1.clean⟩

theorem Paid.gen (a : D.Paid x) (b : D.Name y) : D.Paid (al y x) := by
  have f := a.fine.all b
  obtain ⟨w,h,g⟩ := a
  exact ⟨snoc w _,(S0 m).accept_gen (lab m) (v := y) h b.1 f.1 f.1.1.1.clean rfl,
    g.snoc f.2 h.1.1 f.1.1.1.clean⟩

end Job


end
end Rank.Warp

