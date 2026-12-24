import SIT.SharpDef

/-! # Prefix-count interface for small domains

The graph C is a reader for an existing tape or a simple predicate.
Sharp definability is supplied separately when doing induction. In
particular no induction on the existence of a tape is postulated. -/
namespace SIT.Sharp
open FragBuss

structure PrefixLaw {D : Type} (R : Ops D) (m : D) (P : D → Prop)
    (C : D → D → Prop) : Prop where
  total : ∀ s, R.le s m → ∃ c, C s c
  unique : ∀ {s c c'}, R.le s m → C s c → C s c' → c = c'
  bound : ∀ {s c}, R.le s m → C s c → R.le c s
  zero : C R.zero R.zero
  step : ∀ {s c d}, ¬ R.le m s → C s c → C (R.succ s) d →
    (P s ∧ d = R.succ c) ∨ (¬P s ∧ d = c)

namespace PrefixLaw
variable {D : Type} {R : Ops D} {m : D} {P Q : D → Prop} {C E : D → D → Prop}

theorem congr (H : R.Models 0) (h : PrefixLaw R m P C)
    (p : ∀ s, ¬ R.le m s → (P s ↔ Q s))
    (e : ∀ s, R.le s m → ∀ c, C s c ↔ E s c) : PrefixLaw R m Q E := by
  refine ⟨fun s hs => (h.total s hs).imp (fun c hc => (e s hs c).mp hc),
    fun {_ _ _} l a b => h.unique l ((e _ l _).mpr a) ((e _ l _).mpr b),
    fun {_ _} l a => h.bound l ((e _ l _).mpr a), (e _ (H.discrete.least _) _).mp h.zero, ?_⟩
  intro s c d l a b
  rw [← p s l]
  exact h.step l ((e _ ((H.discrete.total _ _).resolve_right l) _).mpr a)
    ((e _ (H.discrete.discrete l) _).mpr b)

theorem full (H : R.Models 0) (all : ∀ s, ¬ R.le m s → P s) :
    PrefixLaw R m P (fun s c => c = s) :=
  ⟨fun s _ => ⟨s,rfl⟩,fun {_ _ _} _ a b => a.trans b.symm,
    fun {s _} _ e => e.symm ▸ H.discrete.refl s,rfl,
    fun {s _ _} l a b => Or.inl ⟨all s l,b.trans (congrArg R.succ a.symm)⟩⟩

theorem empty (H : R.Models 0) (none : ∀ s, ¬ R.le m s → ¬ P s) :
    PrefixLaw R m P (fun _ c => c = R.zero) :=
  ⟨fun _ _ => ⟨_,rfl⟩,fun {_ _ _} _ a b => a.trans b.symm,
    fun {s _} _ e => e.symm ▸ H.discrete.least s,rfl,
    fun {s _ _} l a b => Or.inr ⟨none s l,b.trans a.symm⟩⟩

end PrefixLaw
end SIT.Sharp
