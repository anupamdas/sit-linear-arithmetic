import Rank.CopyBack

/-!
# All earlier line references survive or refer to an allowed hypothesis
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v u x y z : Text h} {i j k n a b l o d : m.X} {s t : m.Pos} {r : m.Page} {I : m.Source} {U : Theory} {L : Retained w I n} {P : List Fm}


def Exporting (w : Text h) (I : m.Source) (n : m.X) (P : List Fm) :=
  ∀ i j x, Zone w I i j → i+n ≤ j → Written w j x → Provided P x

theorem Retained.earlier (L : Retained w I n) (f : Zone w I i j) (t : j<i+n)
    (lo : i < k) (hi : k ≤ j) (l : b < k) : L.f b < L.f k := by
  obtain ⟨d,rfl⟩ := pred ((nn _).trans_lt lo)
  have u := step_iff.mp hi
  have r := (f.keep (next_iff.mp lo) u).mpr t
  exact (L.mono (next_iff.mp l) (u.le.trans f.hi)).trans_lt (L.strict r (lt_add_one _)
    (hi.trans f.hi))

theorem Copied.earlier (c : Copied L v) (p : Verified w I U) (e : Exporting w I n P)
    (f : Zone w I i j) (t : j<i+n) (lo : i < k) (hi : k ≤ j) (g : Given w I i k x) :
    Prior P v (L.f k) x := by
  obtain ⟨b,l,r,s⟩ := g
  have m := L.earlier f t lo hi l
  rcases s with a|a
  · exact .inr ⟨_,m,c.written p f t r a (l.le.trans hi)⟩
  obtain ⟨z,q⟩ := p.supply a r.positive r.bound
  rcases lt_or_ge b (z+n) with short|long
  · exact .inr ⟨_,m,c.written p q short r q.lt le_rfl⟩
  exact .inl (e _ _ _ q long r)

theorem Copied.steps (c : Copied L v) (p : Verified w I U) (e : Exporting w I n P)
    (R : Rating h U) (a : Written v k x) :
    Formed x ∧ Justified R (Prior P v k) x := by
  obtain ⟨j,d,rfl,i,b,f,l,u,t⟩ := c.back p a
  have g {z} (s : Given w I i j z) := c.earlier p e f t l u s
  obtain ⟨o,y⟩ := p.justified R f d l u
  refine ⟨o,?_⟩
  rcases y with q|⟨z,q,y⟩|⟨z,y,q,s,b⟩
  · exact .inl q
  · exact .inr (.inl ⟨z,g q,g y⟩)
  exact .inr (.inr ⟨z,y,q,g s,b⟩)

theorem Copied.extract (c : Copied L v) (p : Verified w I U) (e : Exporting w I n P)
    (R : Rating h U) (a : Written w (size w) x) (outside : ¬Provided P x) :
    From R P v x := by
  obtain ⟨i,q⟩ := p.supply p.final_flag p.positive le_rfl
  have l : size w < i+n := lt_of_not_ge (fun d => outside (e _ _ _ q d a))
  exact ⟨by rw [c.len]; exact c.written p q l a q.lt le_rfl,fun _ _ => c.steps p e R⟩


end
end Rank.Print

