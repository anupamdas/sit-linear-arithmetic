import Equiv.Unbounded
import Blocks.Compiler
import Blocks.Mixed
import Blocks.Compact

/-! The converse comparison on arbitrary first-order sentences,
using the *same* graph translation for S and all T levels. -/
namespace SIT.Presentation.MSP
open FragBuss Semantics Form FragPresentation FragLengthGraph
variable {k : Nat} {ρ : Nat → Nat}

def Compiled (ρ : Nat → Nat) (a : Formula) :=
  ∃ b : Fm, b.WF ∧ ∀ {D : Type} (R : Ops D) (σ : Val D), R.Basic →
    Means R lengthF → (R.graphs.sat σ b ↔ R.sat (σ ∘ ρ) a)

theorem bounded (h : Below k ρ) (a : Formula) (ba : a.bounded = true) : Compiled ρ a := by
  obtain ⟨b,_,w,_,e⟩ := Blocks.Compiler.compile FragU.cleanLength (fun m => m.hl) a ba h
  exact ⟨b,w,fun {X} R σ hr hl => e ⟨X,R,hr,hl⟩ σ⟩

theorem atomCompiled (h : Below k ρ) (s t : Term) :
    Compiled ρ (.eq s t) ∧ Compiled ρ (.le s t) :=
  ⟨bounded h _ rfl,bounded h _ rfl⟩

theorem compiled (a : Formula) (h : Below k ρ) : Compiled ρ a := by
  induction a generalizing k ρ with
  | eq s t => exact (atomCompiled h s t).1
  | le s t => exact (atomCompiled h s t).2
  | neg a ih =>
    obtain ⟨b,w,e⟩ := ih h
    exact ⟨.neg b,w,fun R σ u o => not_congr (e R σ u o)⟩
  | imp a b ih jh | iff a b ih jh =>
    obtain ⟨a',v,e⟩ := ih h
    obtain ⟨b',w,f⟩ := jh h
    first
    | refine ⟨.imp a' b',⟨v,w⟩,?_⟩
      intro D R σ u o
      exact imp_congr (e R σ u o) (f R σ u o)
    | refine ⟨.iff a' b',⟨v,w⟩,?_⟩
      intro D R σ u o
      exact iff_congr (e R σ u o) (f R σ u o)
  | all x a ih | ex x a ih =>
    obtain ⟨b,w,e⟩ := ih (h.extend x)
    
    first
    | refine ⟨.all k b,w,?_⟩
      intro D R σ u o
      rw [Str.sat,Ops.sat]
      apply forall_congr'
      intro d
      rw [e R _ u o,h.updated]
    | refine ⟨ex k b,w,?_⟩
      intro D R σ u o
      rw [Str.sat_ex,Ops.sat]
      apply exists_congr
      intro d
      rw [e R _ u o,h.updated]
  | ball x t a ih | bex x t a ih =>
    obtain ⟨b,w,e⟩ := ih (h.extend x)
    obtain ⟨g,v,f⟩ := (atomCompiled (h.extend x) (.var x) t).2
    
    first
    | refine ⟨.all k (.imp g b),⟨v,w⟩,?_⟩
      intro D R σ u o
      rw [Str.sat,Ops.sat]
      apply forall_congr'
      intro d
      
      rw [Str.sat,e R _ u o,f R _ u o,h.updated,Ops.sat,Ops.eval,set_self]
    | refine ⟨ex k (conj g b),⟨v,w⟩,?_⟩
      intro D R σ u o
      rw [Str.sat_ex,Ops.sat]
      apply exists_congr
      intro d
      
      rw [Str.sat_conj,e R _ u o,f R _ u o,h.updated,Ops.sat,Ops.eval,set_self]


theorem graph (a : Formula) :
    ∃ b : Fm, b.WF ∧ ∀ {D : Type} (R : Ops D), R.Basic → Means R lengthF →
      (R.graphs.Valid b ↔ ∀ σ, R.sat σ a) := by
  obtain ⟨n,g⟩ := FragPresentation.uniform_support a
  obtain ⟨b,w,e⟩ := compiled a (registers_low n)
  refine ⟨b,w,?_⟩
  intro X R h l
  constructor
  · intro p σ
    let τ := fun i => σ (i-5)
    exact (g R (τ ∘ registers n) σ (by
      intro j hj
      simp [registers,τ,hj])).mp ((e R τ h l).mp (p τ))
  intro p τ
  exact (e R _ h l).mpr (p _)

open Blocks

theorem s_iff {a : Fm} (hw : a.WF) :
    Proves S a ↔ ∀ {D : Type} (R : Ops D),
      R.Basic → PInduction R → Means R lengthF → ∀ σ, R.sat σ (translate a) := by
  constructor
  · intro p X R h j g σ
    exact (translate_sat R σ a).mpr (Blocks.sound ((Blocks.models_iff h g).mpr j) p σ)
  intro p
  apply Blocks.complete hw
  intro X _ M hb σ
  obtain ⟨R,rfl,h,g,j⟩ := Blocks.expansion.mp hb
  exact (translate_sat R σ a).mp (p R h j g σ)

theorem t_iff {a : Fm} (i : Nat) (hw : a.WF) :
    Proves (T i) a ↔ ∀ {D : Type} (R : Ops D),
      R.Models i → ∀ σ, R.sat σ (translate a) := by
  rw [T_iff _ hw]
  simp only [translate_sat,Str.Valid]

theorem functional (a : Formula) :
    ∃ b : Fm, b.WF ∧
      (Proves S b ↔ ∀ {D : Type} (R : Ops D), R.Basic → PInduction R →
        Means R lengthF → ∀ σ, R.sat σ a) ∧
      ∀ i, (Proves (T i) b ↔ ∀ {D : Type} (R : Ops D), R.Models i → ∀ σ, R.sat σ a) := by
  obtain ⟨b,w,e⟩ := graph a
  refine ⟨b,w,?_,?_⟩
  · constructor
    · intro p X R h j g
      exact (e R h g).mp (Blocks.sound ((Blocks.models_iff h g).mpr j) p)
    intro p
    apply Blocks.complete w
    intro X _ M hb
    obtain ⟨R,rfl,h,g,j⟩ := Blocks.expansion.mp hb
    exact (e R h g).mpr (p R h j g)
  intro i
  rw [T_iff _ w]
  constructor
  · intro p X R h
    exact (e R h.toBasic (Sharp.means_length (h.weaken (Nat.zero_le i)))).mp (p R h)
  intro p X R h
  exact (e R h.toBasic (Sharp.means_length (h.weaken (Nat.zero_le i)))).mpr (p R h)

end SIT.Presentation.MSP
