import Rank.SlotBridge

/-!
# Reassembly of the original axiom, including name inequalities
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}

namespace Job
open Sharp.Recast.Axiom (Env Scheme)
open FragLengthGraph (lengthF)
variable {ρ : Env (W0 m)} {t : Sharp.Recast.Axiom.Term} {s : Scheme}

def image (D : Job m) (ρ : Env (W0 m)) : Env (W0 m)
  | .name i => D.p.rename (ρ (.name i))
  | t => D.p.U (ρ t)

theorem checks (a : GuardRoom D.p lengthF) (h : t.checks ρ) : t.checks (D.image ρ) := by
  induction t with
  | lit => trivial
  | name i => exact D.p.renames (ρ (.name i))
  | arg i => exact D.p.sorted (x := ρ (.arg i)) h
  | matrix => exact a.matrix (x := ρ .matrix) h
  | one d t l => exact l h
  | two d t u l r => exact ⟨l h.1,r h.2⟩
  | three d t u v l r q => exact ⟨l h.1,r h.2.1,q h.2.2⟩

theorem inequalities (D : Job m) (g : s.good) (h : s.root.checks ρ) (e : s.sep ρ) :
    s.sep (D.image ρ) := by
  intro t ht
  obtain ⟨a,b⟩ := g.2.2.2.1 t ht
  have p : (ρ (.name t.1)).isName := Sharp.Recast.Axiom.Term.checks_sub h a
  have q : (ρ (.name t.2)).isName := Sharp.Recast.Axiom.Term.checks_sub h b
  exact mt (D.p.rename_inj p q).mp (e t ht)

theorem reassembled (f : GuardRoom D.p lengthF) (g : s.good) (h : s.root.checks ρ)
    (e : s.sep ρ) : (lab m).ax (s.root.eval (D.image ρ)) :=
  g.2.2.2.2 (D.image ρ) (checks f h) (D.inequalities g h e)

end Job

end
end Rank.Warp

