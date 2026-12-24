import SIT.FragCheckRankStandard
import SIT.FragGuardWord

/-!
# The guarded presentation

The unrestricted universal constructor is accepted only with a recognized
guard implication. It passes the requested polarity and rank unchanged
to the consequent. Ordinary bounded quantifiers retain their rank cost.
-/
namespace SIT.FragCheck.Guarded
open FragDef FragTable FragScan Words FragPresentation
open Fold (W Values CanEval Level parser)
noncomputable section
variable {m : Model} (L : Fm) (i : Nat) (lower : W m → Prop)
local notation "hi" => (Nat.le_refl 1)
local notation "G" => (parser m)

def starts (a : W m) := ∃ u, a = m.R.word [.all] ⋄ u

def step (a : W m) (b : Bool) (v : Values m) :=
  (¬ starts a ∧ Fold.rule G i lower a b v) ∨
    ∃ x g d : W m, a = m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g ⋄ d ∧
      x.isName ∧ (parser m).form g ∧ Guard L x g ∧ (parser m).form d ∧ v b d m.stream.empty

theorem step_ext {a : W m} {v w : Values m} {b : Bool}
    (h : ∀ (c : Bool) (d r l : W m), (parser m).form d → l ≠ m.stream.empty →
      a = l ⋄ d ⋄ r → (v c d r ↔ w c d r)) :
    step L i lower a b v ↔ step L i lower a b w := by
  refine or_congr (and_congr Iff.rfl (Fold.rule_ext G i lower h))
    (exists_congr fun x => exists_congr fun g => exists_congr fun d =>
      and_congr_right fun eq => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun hd => ?_)
  apply h b _ _ (m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g) hd
  · exact fun e => One.ne (a := m.R.word [.all]) rfl (m.stream.unit e).1
  · rw [eq,rightId]; simp only [assoc]

variable {L i lower} {Γ : Ctx m.D} {a : WFn m.h Γ} {v : Γ.X → Values m}

private theorem tail_def (d : Tok) (ha : WNum m.h Γ a)
    {F : Γ.X → W m → Prop}
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u : WFn m.h Δ},
      WNum m.h Δ u → Both m.O Δ (fun x => F (r x) (u x))) :
    Both m.O Γ (fun x => ∃ u, a x = m.R.word [d] ⋄ u ∧ F x u) := by
  refine (ha.cut hi (F := fun x t u => t = m.R.word [d] ∧ F x u)
    (fun {_ _} e {_ _} ht hu => (ht.eq (WNum.word m.h _ [d])).and (hf e hu))).congr ?_
  intro x
  exact ⟨fun ⟨_,u,h,rfl,p⟩ => ⟨u,h,p⟩,fun ⟨u,h,p⟩ => ⟨_,u,h,rfl,p⟩⟩

theorem starts_def (ha : WNum m.h Γ a) : Both m.O Γ (fun x => starts (a x)) :=
  (tail_def .all ha (F := fun _ u => u = u) (fun {_ _} _ {_} hu => hu.eq hu)).congr
    (fun _ => by simp [starts])

theorem step_def (L : Fm) (i : Nat) (hl : Delta m.h lower)
    (ha : WNum m.h Γ a) (hv : CanEval m Γ v) (b : Bool) :
    Both m.O Γ (fun x => step L i lower (a x) b (v x)) := by
  refine ((starts_def ha).neg.and (Fold.rule_def G i hl ha hv b)).or ?_
  let Q (y : Γ.X) (x g d : W m) := x.isName ∧ (parser m).form g ∧ Guard L x g ∧ (parser m).form d ∧
    v y b d m.stream.empty
  refine (tail_def .all ha (F := fun y u => ∃ x z, u = x ⋄ z ∧ ∃ s,
    z = m.R.word [.imp] ⋄ s ∧ ∃ g d, s = g ⋄ d ∧ Q y x g d) ?_).congr ?_
  · intro Δ r e u hu
    apply hu.cut hi
    intro Θ s f x z hx hz
    apply tail_def .imp hz
    intro Υ t l w hw
    apply hw.cut hi
    intro Ξ q k g d hg hd
    have p := hx.lift (l.comp k)
    exact (Delta.isName m.h p).and (((parser m).test hg).and ((guard_def L p hg).and
      (((parser m).test hd).and (hv (e.comp (f.comp (l.comp k))) hd (WNum.empty m.h Ξ) b))))
  intro y
  constructor
  · rintro ⟨_,h,x,_,rfl,_,rfl,g,d,rfl,z⟩
    exact ⟨x,g,d,h,z⟩
  · rintro ⟨x,g,d,h,z⟩
    exact ⟨_,h,x,_,rfl,_,rfl,g,d,rfl,z⟩

def engine (L : Fm) (i : Nat) (hl : Delta m.h lower) : Fold.Engine G where
  op := step L i lower
  agree := step_ext L i lower
  test := fun ha hv b => step_def L i hl ha hv b

def next (L : Fm) (i : Nat) (hl : Delta m.h lower) : Level m :=
  ⟨Fold.root (engine L i hl),Fold.root_def (engine L i hl)⟩

private theorem bottom (m : Model) : Delta m.h (fun _ => False) := by
  intro Γ a ha
  exact (ha.eq ha).neg.congr (fun _ => by simp)

def levels (m : Model) (L : Fm) : Nat → Level m
  | 0 => next L 0 (lower := fun _ => False) (bottom m)
  | i + 1 => next L (i+1) (lower := (levels m L i).holds false) ((levels m L i).delta false)

def holds (m : Model) (L : Fm) (i : Nat) := (levels m L i).holds

def prior (m : Model) (L : Fm) : Nat → W m → Prop
  | 0 => fun _ => False
  | i + 1 => holds m L i false

theorem holds_def (m : Model) (L : Fm) (i : Nat) (b : Bool) :
    Delta m.h (holds m L i b) := (levels m L i).delta b

variable {w x y u d : W m}

theorem unfold_holds (h : (parser m).form w) (L : Fm) (i : Nat) (b : Bool) :
    holds m L i b w ↔ step L i (prior m L i) w b (fun c d _ => holds m L i c d) := by
  cases i with
  | zero => exact Fold.root_eq (engine L 0 (lower := fun _ => False) (bottom m)) h b
  | succ i => exact Fold.root_eq (engine L (i+1) (lower := (levels m L i).holds false) ((levels m L i).delta false)) h b

end
end SIT.FragCheck.Guarded
