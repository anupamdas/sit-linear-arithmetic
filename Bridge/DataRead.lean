import Bridge.DescriptionData
import Bridge.Make
import Bridge.Coverage
import Bridge.View
import Bridge.Literal
import SIT.FragModalTail

/-!
# Sharp parameters for completed description data

Only the original input and the two tapes are needed by the lookup,
with three numerical parameters for name descriptions. An arbitrary
earlier assignment can be preserved as these parameters are added.
-/
namespace SIT.Sharp.Recast.Build.Data
variable [View]
open FragDef Semantics FragLengthGraph Slots
noncomputable section
variable {m : World} {Γ Δ : Ctx m.D} {p a b : m.R.Word} {W : List Nat}
    {d : Nat} {σ : Val m.D} {x : Γ.X} (u : Data p d W)

structure Readers (u : Data p d W) (Γ : Ctx m.D) : Prop where
  input : Counted m Γ (fun _ => p)
  z : Num m.O Γ (fun _ => u.z)
  t : Num m.O Γ (fun _ => u.t)
  Z : Num m.O Γ (fun _ => u.Z)
  w : Num m.O Γ (fun _ => u.w)
  nameCap : Num m.O Γ (fun _ => u.nameCap)
  block : Num m.O Γ (fun _ => u.block)
  side : Num m.O Γ (fun _ => u.side)

variable {u} in
theorem Readers.lift (h : u.Readers Γ) {r : Δ.X → Γ.X} (e : Ext Δ Γ r) : u.Readers Δ :=
  ⟨h.input.lift e,h.z.lift e,h.t.lift e,h.Z.lift e,h.w.lift e,
    h.nameCap.lift e,h.block.lift e,h.side.lift e⟩

variable {u} in
theorem Readers.name (h : u.Readers Γ) : Binds m Γ (fun _ => u.name) :=
  Recast.Names.Graph.binds (m := m) W h.nameCap h.block h.side (fun _ => u.names)

variable {u} in
theorem Readers.get (h : u.Readers Γ) : Binds m Γ (fun _ => u.get) :=
  Lookup.binds d h.input h.z h.t h.Z (Num.emb m.h Γ (rate W)) h.w

variable {u} in
theorem Readers.atSlot (h : u.Readers Γ) : QuadDef m.O Γ (fun _ => At p d u.z u.t) :=
  at_def d h.input h.z h.t

theorem withReaders (hx : Γ.sat σ x) {Q : Prop}
    (k : ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s →
      ∀ {τ : Val m.D} {y : Δ.X}, Δ.sat τ y → s y = x → u.Readers Δ → Q) :
    Q := by
  let U := fun y => y = x
  let B := Γ.sub U
  have hv : B.sat σ ⟨x,rfl⟩ := hx
  apply Counted.withWord (m := m) hv p
  intro A r e τ y hy hp
  let A1 := A.addParam u.z
  let A2 := A1.addParam u.t
  let A3 := A2.addParam u.Z
  let A4 := A3.addParam u.w
  let A5 := A4.addParam u.nameCap
  let A6 := A5.addParam u.block
  let A7 := A6.addParam u.side
  let e6 := A6.addExt u.side
  let e5 := (A5.addExt u.block).comp e6
  let e4 := (A4.addExt u.nameCap).comp e5
  let e3 := (A3.addExt u.w).comp e4
  let e2 := (A2.addExt u.Z).comp e3
  let e1 := (A1.addExt u.t).comp e2
  let e0 := (A.addExt u.z).comp e1
  have h1 := Ctx.addSat hy u.z
  have h2 := Ctx.addSat h1 u.t
  have h3 := Ctx.addSat h2 u.Z
  have h4 := Ctx.addSat h3 u.w
  have h5 := Ctx.addSat h4 u.nameCap
  have h6 := Ctx.addSat h5 u.block
  have h7 := Ctx.addSat h6 u.side
  exact k (Δ := A7) ((Γ.subExt U).comp (e.comp e0)) h7 (r y).property
    ⟨hp.lift e0,(Num.param A m.O u.z).lift e1,(Num.param A1 m.O u.t).lift e2,
      (Num.param A2 m.O u.Z).lift e3,(Num.param A3 m.O u.w).lift e4,
      (Num.param A4 m.O u.nameCap).lift e5,(Num.param A5 m.O u.block).lift e6,
      Num.param A6 m.O u.side⟩

theorem withLookup (hx : Γ.sat σ x) {Q : Prop}
    (k : ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s →
      ∀ {τ : Val m.D} {y : Δ.X}, Δ.sat τ y → s y = x → Counted m Δ (fun _ => p) →
        Binds m Δ (fun _ => u.name) → Binds m Δ (fun _ => u.get) → Q) : Q :=
  u.withReaders hx (fun {_ _} e {_ _} h eq r => k e h eq r.input r.name r.get)

/-- Totalisation outside the domain never affects the readout on a
retained key or a printed formula. -/
def term (a : m.R.Word) : m.R.Word := by
  classical
  exact if h : ∃ b, u.get a b then h.choose else m.stream.empty

theorem term_eq (h : u.get a b) : u.term a = b := by
  classical
  have yes := Exists.intro b h
  rw [term,dif_pos yes]
  exact u.single yes.choose_spec h

theorem term_get (h : Mark.retained lengthF p d a) : u.get a (u.term a) := by
  obtain ⟨b,hb⟩ := u.total h
  rwa [u.term_eq hb]

theorem line_get (h : m.stream.member p a) : u.get a (u.term a) :=
  u.term_get (Mark.line_retained _ _ h)

theorem term_size (h : Mark.retained lengthF p d a) :
    m.O.le (m.h.size (u.term a)) (m.O.mul (m.R.emb (rate W)) (m.h.size a)) :=
  u.linear (u.term_get h)

theorem term_equation (h : Mark.retained lengthF p d a) :
    body (Node.layout W) u.name u.get (Mark.marked lengthF p d) a (u.term a) :=
  u.equation (u.term_get h)

theorem read_term (hg : Binds m Γ (fun _ => u.get))
    {v : WFn m.h Γ} (hv : WordDef m Γ v)
    (h : ∀ y, Mark.retained lengthF p d (v y))
    {P : Γ.X → m.R.Word → Prop} (hP : OnWords m Γ P) :
    Pred m.O Γ (fun y => P y (u.term (v y))) := by
  let e : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩
  refine (hg e hv (G := P) hP).congr ?_
  intro y
  exact ⟨fun ⟨b,hb,g⟩ => (u.term_eq hb).symm ▸ g,fun g => ⟨_,u.term_get (h y),g⟩⟩

theorem reads_map (hg : Binds m Γ (fun _ => u.get)) (f : m.R.Word → m.R.Word)
    (hf : ∀ {Δ : Ctx m.D} {v : WFn m.h Δ}, WordDef m Δ v → WordDef m Δ (fun y => f (v y))) :
    Chronological.Reads m Γ (fun _ => p) (fun _ a => f (u.term a)) := by
  intro Δ r e a ha member P hP
  apply u.read_term (hg.lift e) ha.toWordDef
    (fun y => Mark.line_retained _ _ (member y)) (P := fun y b => P y (f b))
  intro Θ s g b hb
  exact hP g (hf hb)

def lifted (a : m.R.Word) :=
  Syntax.printed (fun _ : Unit => u.term a) (FragModal.Replay.liftPattern Ordinary.checker)

theorem reads (hg : Binds m Γ (fun _ => u.get)) :
    Chronological.Reads m Γ (fun _ => p) (fun _ => u.lifted) := by
  apply u.reads_map hg (fun a =>
    Syntax.printed (fun _ : Unit => a) (FragModal.Replay.liftPattern Ordinary.checker))
  intro Δ v hv
  exact WordDef.printed (m := m) (f := fun y (_ : Unit) => v y)
    (fun _ => hv) (FragModal.Replay.liftPattern Ordinary.checker)

end
end SIT.Sharp.Recast.Build.Data
