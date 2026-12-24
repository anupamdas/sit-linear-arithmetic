import Rank.SourceLawsSyntax

/-! The semantic label for consequences is closed under the original rules. -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
noncomputable section

set_option maxRecDepth 4096
namespace Real
open Sharp.Grammar Sharp.MatrixScan Sharp.Syntax
open FragLengthGraph (lengthF)

local notation "N" => Engine.std
variable {Δ : Fm → Prop} {U : Engine.std.X → Prop} {x y z : Engine.std.X} {a b c : T N}



open Blocks.Polynomial

theorem emb_self (x : Engine.std.X) : x = (W0 N).R.emb x := by
  rw [emb]
  exact (std_cast x).symm

theorem form_code (t : own Δ U 2 x) : ∃ A : Fm, x = (code A : Engine.std.X) := by
  obtain ⟨a,rfl,f⟩ := two t
  obtain ⟨A,u⟩ := ((half_anchor (level N)).form (emb_self a.code)).mp f
  exact ⟨A,u.symm⟩

theorem name_code (t : own Δ U 1 x) : ∃ i : ℕ, x = (pack (varWord i) : Engine.std.X) := by
  obtain ⟨a,rfl,f⟩ := one t
  obtain ⟨i,u⟩ := (StringArithmetic.isVar_iff _).mp
    (((half_anchor (level N)).name (emb_self a.code)).mp f)
  exact ⟨i,u⟩

theorem pair_imp (A B : Fm) :
    c₂ (m := N) .imp (code A) (code B) = (code (.imp A B) : Engine.std.X) := by
  have g : Warp.std N (.imp A B) = tok N .imp ⋄ Warp.std N A ⋄ Warp.std N B :=
    word_imp (W0 N).R (W0 N).ind (half_anchor (level N)) A B
  change c₂ (m := N) .imp (pack (word A)) (pack (word B)) = pack (word (.imp A B))
  rw [← stdCode,← stdCode,← stdCode,twoCode]
  exact eqcode.mp g.symm

theorem pair_all (i : ℕ) (A : Fm) :
    c₂ (m := N) .all (pack (varWord i)) (code A) = (code (.all i A) : Engine.std.X) := by
  have g : Warp.std N (.all i A) = tok N .all ⋄ letter N i ⋄ Warp.std N A :=
    word_all (W0 N).R (W0 N).ind (half_anchor (level N)) i A
  change c₂ (m := N) .all (pack (varWord i)) (pack (word A)) = pack (word (.all i A))
  rw [← stdCode,← stdCode,← stdCode,twoCode]
  exact eqcode.mp g.symm

theorem steps (d : Blocks.Closed Δ) (U : Engine.std.X → Prop) (x y : Engine.std.X) :
    proofLaws (own Δ U) x y := by
  constructor
  · intro l b e
    obtain ⟨A,rfl,t⟩ := four l
    obtain ⟨B,rfl⟩ := form_code b
    rw [pair_imp] at e
    exact ⟨b.1,B,rfl,d.mp _ _ (record e) t⟩
  intro l b
  obtain ⟨i,rfl⟩ := name_code l
  obtain ⟨A,rfl,t⟩ := four b
  rw [pair_all]
  exact fun e => ⟨e.1,_,rfl,d.gen i A t⟩

theorem axioms (d : Blocks.Closed Δ) (U : Engine.std.X → Prop) : axiomLaw N (own Δ U) := by
  intro x v b h
  obtain ⟨a,rfl,f⟩ := two b
  have test : ∀ k x, own Δ U (sticker k) x →
      ∃ w : T N, x = w.code ∧ FragCheck.Pattern.test (exam (W0 N)) k w := by
    intro k x u
    cases k with
    | name => exact one u
    | form => exact two u
    | matrix => exact three u
  have ax : (lab N).ax a :=
    asks_true test (ρ := fun _ => nil N) (σ := fun _ => pack [])
      (fun _ => literal N []) (queries .pind) h
  obtain ⟨A,e,p⟩ := ((half_anchor (level N)).ax (emb_self a.code)).mp ax
  exact ⟨v.1,A,e.symm,d.thm A ⟨[],.snoc .nil (.ax p)⟩⟩

end Real
end
end Rank.Gap.Check
