import Rank.Admission

/-!
# Separation for the concrete ordinary proof predicate from ambient ordinary data
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {J : Sheet m} {T T' : Trail A} {B C : Fm} {l o : m.X} {δ : Tok} {D : ℕ} {U : Theory} {c : Channel} {R : Rating h U} {I : m.Source} {f : ℕ → m.X}


open Blocks (S RelModels Proves Closed)

structure Ambient (P F : List Fm) (n : m.X) (J : Sheet m) : Prop where
  land : V.Landscape J
  sizes : Threshold (land.grid P) (V.val n) (V.val (m.R.len n))
  gap : V.NoShort P F (V.val (m.R.len n))
  issued : ∀ a ∈ P, ∃ w : Text (m := m) V.theory, J.Issued a w

theorem Ambient.separate {V : Face A m.R} (d : V.Ambient P F n J)
    (out : ∀ a ∈ F, a ∉ P) :
    RelModels (V.domain (d.land.grid P)).ops.graphs ∧
    (∀ a ∈ P, (V.domain (d.land.grid P)).ops.graphs.Valid (box .pind a)) ∧
    (∀ a ∈ F, (V.domain (d.land.grid P)).ops.graphs.Valid (Form.neg (box .pind a))) := by
  refine ⟨V.printed_model _,?_,fun a f =>
    V.refuse (d.land.atlas P) d.sizes d.gap a f (out a f)⟩
  intro a p
  obtain ⟨w,h⟩ := d.issued a p
  exact d.land.admit_word h p

/-- For the basic separation it suffices to align a single ordinary proof
of the consistency sentence, with no short refutation from it. -/
theorem Ambient.single {V : Face A m.R}
    (d : V.Ambient [consistency .pind] [Form.bot] n J) :
    ¬ Proves S (goal .pind) := by
  obtain ⟨h,p,f⟩ := d.separate (by
    intro a u; obtain rfl := List.mem_singleton.mp u
    rw [List.mem_singleton]
    intro b; cases b)
  intro e
  exact Blocks.sound h e (fun _ => (V.domain _).ops.zero)
    (f _ (by simp) _) (p _ (by simp) _)

def OrdinarySupply (Γ : Fm → Prop) :=
  ∀ P F : List Fm, (∀ a ∈ P, Γ a) → (∀ a ∈ F, ¬Γ a) →
    ∃ (K : Type) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K),
    ∃ (A : Binary K) (m : Engine) (V : Face A m.R) (n : m.X) (J : Sheet m),
      V.Ambient P F n J

theorem OrdinarySupply.finite {Γ : Fm → Prop} (g : OrdinarySupply Γ) :
    Blocks.FiniteSeparation (box .pind) Γ := by
  intro P F p f
  obtain ⟨K,h1,h2,h3,A,m,V,n,J,d⟩ := g P F p f
  exact ⟨_,inferInstance,_,d.separate (fun a ha hp => f a ha (p a hp))⟩

theorem s_counter (g : ∀ Δ, Closed Δ → OrdinarySupply Δ) :
    ∃ (D : Type) (_ : Nonempty D) (M : Str D), RelModels M ∧
      M.Valid (consistency .pind) ∧ M.Valid (box .pind (consistency .pind)) ∧
      M.Valid (Form.neg (box .pind (box .pind (consistency .pind)))) :=
  Blocks.countermodel Print.correct (fun Δ c => (g Δ c).finite)

theorem s_negative (g : ∀ Δ, Closed Δ → OrdinarySupply Δ) :
    ¬Proves S (goal .pind) ∧ ¬Proves S (Blocks.d3 (box .pind) (consistency .pind)) :=
  Blocks.negative Print.correct (fun Δ c => (g Δ c).finite)


end
end Rank.Face

