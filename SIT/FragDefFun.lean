import SIT.FragDef
import SIT.FragWord

/-! # Terms, two-sided definitions and conditional contexts
An ordinary bounded existential with a single-valued, total graph can
be used in a two-sided test. By contrast, arbitrary witness blocks are
used only at positive polarity. -/

namespace SIT.FragBuss.Ops.Models
variable {D : Type} {R : Ops D} {i : Nat}
noncomputable def toGraphModel (H : R.Models i) : FragModal.Model (graphFragment i) :=
  ⟨D,R.graphs,H.ring,H.discrete.models,H.ind.graphs⟩
end SIT.FragBuss.Ops.Models

namespace SIT.FragDef
open FragBuss Semantics

variable {D : Type} {R : Ops D} {Γ Δ : Ctx D}
    {r : Δ.X → Γ.X} {P Q : Rel Γ} {a b c : Fn Γ}
    {i : Nat} {H : R.Models i}

def Ctx.sub (Γ : Ctx D) (P : Rel Γ) : Ctx D where
  X := Subtype P
  next := Γ.next
  sat σ x := Γ.sat σ x.val
  stable := fun h => Γ.stable h

theorem Ctx.subExt (Γ : Ctx D) (P : Rel Γ) : Ext (Γ.sub P) Γ Subtype.val :=
  ⟨Nat.le_refl _,fun h => h⟩

theorem Sig.guard (hp : Sig R Γ P)
    (hq : Sig R (Γ.sub P) (fun x => Q x.val)) : Sig R Γ (fun x => P x ∧ Q x) := by
  obtain ⟨v,hv,dv⟩ := hq
  obtain ⟨u,hu,du⟩ := hp
  rw [Formula.test_iff] at hu hv
  refine ⟨.neg (.imp u (.neg v)),Formula.test_iff.mpr ⟨?_,?_⟩,?_⟩
  · simp [Formula.bounded,hu.1,hv.1]
  · exact Nat.max_le.mpr ⟨hu.2,hv.2⟩
  · intro σ x h
    by_cases p : P x
    · have g := dv σ ⟨x,p⟩ h
      change R.sat σ v ↔ Q x at g
      simp [Ops.sat,du σ x h,g,p]
    · simp [Ops.sat,du σ x h,p]

theorem Both.guard (hp : Both R Γ P)
    (hq : Both R (Γ.sub P) (fun x => Q x.val)) : Both R Γ (fun x => P x ∧ Q x) := by
  refine ⟨hp.yes.guard hq.yes,?_⟩
  exact (hp.no.or (hp.yes.guard (Q := fun x => ¬Q x) hq.no)).congr
    (fun x => by by_cases h : P x <;> simp [h])

theorem Num.congr (ha : Num R Γ a) (e : ∀ x, a x = b x) : Num R Γ b :=
  (show a = b from funext e) ▸ ha

/-- Bounded existential with an arbitrary extension of the initial context. -/
theorem Num.bind (ha : Num R Γ a) {F : Γ.X → D → Prop}
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Sig R Δ (fun x => F (r x) (v x))) :
    Sig R Γ (fun x => ∃ v, R.le v (a x) ∧ F x v) :=
  ha.bex (F := F) (hf Γ.ext (Num.last R Γ))

theorem Num.somePos (ha : Num R Γ a) {F : Γ.X → D → Prop}
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Both R Δ (fun x => F (r x) (v x))) :
    Both R Γ (fun x => ∃ v, R.le v (R.len (a x)) ∧ F x v) :=
  ha.find (F := F) (hf Γ.ext (Num.last R Γ))

theorem Num.eachPos (ha : Num R Γ a) {F : Γ.X → D → Prop}
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Both R Δ (fun x => F (r x) (v x))) :
    Both R Γ (fun x => ∀ v, R.le v (R.len (a x)) → F x v) :=
  ha.scan (F := F) (hf Γ.ext (Num.last R Γ))

theorem Num.useUnique (ha : Num R Γ a) {F G : Γ.X → D → Prop}
    (graph : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Sig R Δ (fun x => G (r x) (v x)))
    (existsOne : ∀ x, ∃ v, R.le v (a x) ∧ G x v ∧ ∀ w, R.le w (a x) → G x w → w = v)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Both R Δ (fun x => F (r x) (v x))) :
    Both R Γ (fun x => ∃ v, R.le v (a x) ∧ G x v ∧ F x v) := by
  constructor
  · apply ha.bind
    intro Δ r e v hv
    exact (graph e hv).and (hf e hv).yes
  · refine (ha.bind (F := fun x v => G x v ∧ ¬F x v) ?_).congr ?_
    · intro Δ r e v hv
      exact (graph e hv).and (hf e hv).no
    intro x
    obtain ⟨v,hv,gv,unique⟩ := existsOne x
    constructor
    · rintro ⟨w,hw,gw,nw⟩ ⟨z,hz,gz,fz⟩
      exact nw (((unique z hz gz).trans (unique w hw gw).symm) ▸ fz)
    · intro h
      exact ⟨v,hv,gv,fun f => h ⟨v,hv,gv,f⟩⟩

theorem Num.emb (H : R.Models i) (Γ : Ctx D) (n : Nat) :
    Num R Γ (fun _ => H.ring.emb n) := by
  induction n with
  | zero => rw [H.emb_zero]; exact Num.zero R Γ
  | succ n ih =>
    exact ih.succ.congr (fun _ => (H.ring.succ n _).mpr rfl)

theorem Num.radd (H : R.Models i) (ha : Num R Γ a) (hb : Num R Γ b) :
    Num R Γ (fun x => H.ring.addFn (a x) (b x)) :=
  (ha.add hb).congr fun _ => (H.add_eq _ _).symm

theorem Num.rmul (H : R.Models i) (ha : Num R Γ a) (hb : Num R Γ b) :
    Num R Γ (fun x => H.ring.mulFn (a x) (b x)) :=
  (ha.mul hb).congr fun _ => (H.mul_eq _ _).symm

theorem Num.lt (H : R.Models i) (ha : Num R Γ a) (hb : Num R Γ b) :
    Both R Γ (fun x => H.ring.LT (a x) (b x)) := (hb.le ha).neg

abbrev WFn (H : R.Models i) (Γ : Ctx D) := Γ.X → H.ring.Word
structure WNum (H : R.Models i) (Γ : Ctx D) (w : WFn H Γ) : Prop where
  scale : Num R Γ (fun x => (w x).scale)
  raw : Num R Γ (fun x => (w x).raw)

variable {w y : WFn H Γ}
theorem WNum.lift (hw : WNum H Γ w) (e : Ext Δ Γ r) : WNum H Δ (fun x => w (r x)) :=
  ⟨hw.scale.lift e,hw.raw.lift e⟩
theorem WNum.code (hw : WNum H Γ w) : Num R Γ (fun x => (w x).code) :=
  hw.raw.radd H hw.scale
theorem WNum.eq (hw : WNum H Γ w) (hy : WNum H Γ y) :
    Both R Γ (fun x => w x = y x) := by
  refine ((hw.scale.eq hy.scale).and (hw.raw.eq hy.raw)).congr ?_
  intro x
  exact ⟨fun h => RingOps.Word.ext h.1 h.2,fun e => by rw [e]; exact ⟨rfl,rfl⟩⟩
theorem WNum.cat (hw : WNum H Γ w) (hy : WNum H Γ y) (hi : 1 ≤ i) :
    WNum H Γ (fun x => (FragWord.stream H.ring (H.ind.weak hi)).cat (w x) (y x)) :=
  ⟨hw.scale.rmul H hy.scale,hw.raw.radd H (hw.scale.rmul H hy.raw)⟩
theorem WNum.empty (H : R.Models i) (Γ : Ctx D) :
    WNum H Γ (fun _ => RingOps.Word.empty H.ring) :=
  ⟨Num.emb H Γ 1,Num.emb H Γ 0⟩
theorem WNum.sep (H : R.Models i) (Γ : Ctx D) :
    WNum H Γ (fun _ => RingOps.Word.sep H.ring) :=
  ⟨Num.emb H Γ 16,Num.emb H Γ 13⟩
end SIT.FragDef
