import Rank.Extend

/-!
# Unconditional distribution and generalization in the polynomial-induction theory
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

theorem append_mp (A B : Fm)
    (x : m.R.sat (Blocks.pair p (code (Form.imp A B))) (functional .pind))
    (y : m.R.sat (Blocks.pair q (code A)) (functional .pind)) :
    ∃ r, m.R.sat (Blocks.pair r (code B)) (functional .pind) := by
  obtain ⟨I,_,u,_,v⟩ := unpack x
  obtain ⟨J,_,z,_,t⟩ := unpack y
  obtain ⟨L,e,b,f⟩ := u.both z
  rw [v] at b
  rw [t] at f
  exact e.extend (.inl ⟨A,b,f⟩)

theorem append_gen (A : Fm) (i : ℕ)
    (x : m.R.sat (Blocks.pair p (code A)) (functional .pind)) :
    ∃ r, m.R.sat (Blocks.pair r (code (Form.all i A))) (functional .pind) := by
  obtain ⟨_,_,u,_,v⟩ := unpack x
  have h := u.last.offered
  rw [v] at h
  exact u.extend (.inr ⟨A,i,rfl,h⟩)

theorem mp : Blocks.ModelMP (functional .pind) := by
  intro M h A B p q
  let N : Engine := ⟨M.D,M.O,M.h,h⟩
  have eq (i : ℕ) : M.std.emb i = (i : N.X) := Face.ground (m := N) M.std i
  rw [eq,eq,eq]
  exact append_mp (m := N) A B

theorem gen : Blocks.ModelGen (functional .pind) := by
  intro M h A i p
  let N : Engine := ⟨M.D,M.O,M.h,h⟩
  have eq (i : ℕ) : M.std.emb i = (i : N.X) := Face.ground (m := N) M.std i
  rw [eq,eq]
  exact append_gen (m := N) A i

theorem laws : Blocks.Fixed (box .pind) :=
  Blocks.laws Print.calibrated (reads .pind) (bounded .pind) mp gen

theorem d2 (A B : Fm) :
    Blocks.Proves Blocks.S (Form.imp (box .pind (Form.imp A B))
      (Form.imp (box .pind A) (box .pind B))) := laws.d2 A B

theorem generalization (i : ℕ) (A : Fm) :
    Blocks.Proves Blocks.S (Form.imp (box .pind A) (box .pind (Form.all i A))) :=
  laws.gen i A

theorem trace {D : Type} [Nonempty D] {M : Str D} (s : Blocks.RelModels M)
    {Γ : Fm → Prop} (t : Blocks.IsTrace M (box .pind) Γ) : Blocks.Closed Γ :=
  t.closed s laws

theorem all_traces (g : ∀ Γ, Blocks.Closed Γ → Face.OrdinarySupply Γ)
    (Γ : Fm → Prop) :
    (∃ (D : Type) (_ : Nonempty D) (M : Str D), Blocks.RelModels M ∧
      Blocks.IsTrace M (box .pind) Γ) ↔ Blocks.Closed Γ :=
  Blocks.trace_iff (Blocks.B_wf _) laws (fun Δ d => (g Δ d).finite)


end
end Rank.Engine

