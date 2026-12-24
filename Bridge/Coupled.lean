import Bridge.LineInduction

/-!
# Verifying two tapes together

A checkpoint is a prefix of a fixed output. The induction formula
asks for the cut position of such a checkpoint. Both input and output
are actual model words whose count tapes have already been fixed.
-/
namespace SIT.Sharp.Recast
open Semantics FragDef
variable {m : World} {Γ : Ctx m.D} {σ : Val m.D} {x : Γ.X} {p q : WFn m.h Γ}

abbrev ValidPrefix (w : m.R.Word) :=
  m.stream.good (m.stream.ok (Recast.labels m)) w

def Checkpoint (w : m.R.Word) (P : m.R.Word → Prop) :=
  ∃ u, Pref u w ∧ ValidPrefix u ∧ P u

theorem Counted.checkpoint (hq : Counted m Γ q) {P : Γ.X → m.R.Word → Prop}
    (h : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u : WFn m.h Δ},
      Counted m Δ u → Pred m.O Δ (fun y => P (r y) (u y))) :
    Pred m.O Γ (fun y => Checkpoint (q y) (P y)) := by
  refine (hq.cut (F := fun y u _ => ValidPrefix u ∧ P y u)
    (fun {_ _} e {_ _} hu _ => (Recast.local_good hu).and (h e hu))).congr ?_
  intro y
  exact ⟨fun ⟨u,v,g,f⟩ => ⟨u,⟨v,g⟩,f⟩,fun ⟨u,⟨v,g⟩,f⟩ => ⟨u,v,g,f⟩⟩

theorem coupled_induct (hx : Γ.sat σ x) (hp : Counted m Γ p) (hq : Counted m Γ q)
    {P : Γ.X → m.R.Word → m.R.Word → Prop}
    (sharp : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u v : WFn m.h Δ},
      Counted m Δ u → Counted m Δ v → Pred m.O Δ (fun y => P (r y) (u y) (v y)))
    (start : Checkpoint (q x) (P x m.stream.empty))
    (step : ∀ u a v, m.stream.segment (p x) u a → Pref v (q x) → ValidPrefix v →
      P x u v → Checkpoint (q x) (P x (m.stream.push u a))) :
    ∀ u, Pref u (p x) → m.stream.breakAt u → Checkpoint (q x) (P x u) := by
  refine line_induct hx hp (P := fun y u => Checkpoint (q y) (P y u)) ?_ start ?_
  · intro Δ r e u hu
    apply Counted.checkpoint (hq.lift e) (P := fun y => P (r y) (u y))
    intro Θ s f v hv
    exact sharp (e.comp f) (hu.lift f) hv
  · rintro u a seg ⟨v,pref,valid,h⟩
    exact step u a v seg pref valid h

theorem checkpoint_induct (hx : Γ.sat σ x) (hq : Counted m Γ q)
    {P : Γ.X → m.D → m.R.Word → Prop}
    (sharp : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {i : Fn Δ} {v : WFn m.h Δ},
      Num m.O Δ i → Counted m Δ v → Pred m.O Δ (fun y => P (r y) (i y) (v y)))
    (start : Checkpoint (q x) (P x m.O.zero))
    (step : ∀ i v, Pref v (q x) → ValidPrefix v →
      P x i v → Checkpoint (q x) (P x (m.O.succ i))) :
    ∀ i, Checkpoint (q x) (P x i) := by
  refine Sharp.induct m.h (F := fun y i => Checkpoint (q y) (P y i)) hx ?_ start ?_
  · apply Counted.checkpoint (hq.lift Γ.ext) (P := fun y => P y.1 y.2)
    intro Δ r e v hv
    exact sharp (Γ.ext.comp e) ((Num.last m.O Γ).lift e) hv
  · rintro i ⟨v,pref,valid,h⟩
    exact step i v pref valid h

end SIT.Sharp.Recast
