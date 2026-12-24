import Bridge.Request

/-! # One certificate band, indexed by the pair of literal names -/
namespace SIT.Sharp.Recast.Names
variable [View]
open FragDef Semantics Build Padded Sharp.Padded
noncomputable section
variable {m : World} {Γ Δ : Ctx m.D} {p B q out : m.R.Word} {H : Request m → Prop}
    {d : Nat} {W : List Nat} {u : Data p d W} {i j a b : m.D}

def pairScript (g : Programs W) (u : Data p d W) (a b i j : m.D) :=
  let n := m.O.succ (m.O.len (m.O.add i j))
  group m a b n (m.O.mul (m.R.emb g.rate) n) (g.rows m u.nameCap u.block u.side i j)

def Scanned (u : Data p d W) (x : m.R.Word) (i : m.D) :=
  Index m x i ∧ m.O.le (m.O.len i) u.block

def issue (g : Programs W) (u : Data p d W) (H : Request m → Prop) (a b : m.D) :
    Script m := fun l r v => ∃ t, H t ∧ ∃ i, Scanned u t.1 i ∧
      ∃ j, Scanned u t.2 j ∧ pairScript g u a b i j l r v

theorem Scanned.existsScan (u : Data p d W) {x : m.R.Word}
    (hn : x.isName) (hl : m.O.le (m.h.size x) (m.O.succ (m.h.size B)))
    (hp : m.O.le (m.h.size B) (m.O.len p.code)) :
    ∃ i, Scanned u x i ∧ m.O.le i (m.h.size B) := by
  obtain ⟨i,h⟩ := Sharp.Names.Index.exists_index (m:=m) hn
  rw [h.size] at hl
  have le := (m.h.discrete.add_le i (m.h.size B) m.O.one).mpr hl
  exact ⟨i,⟨h,m.R.trans (m.h.len_mono (m.R.trans le hp)) u.nameBound⟩,le⟩

theorem Asked.layout (h : Asked B H) (g : Programs W) (u : Data p d W)
    (a b : m.D) (hp : m.O.le (m.h.size B) (m.O.len p.code)) :
    ∃ t, H t ∧ ∃ i j, Scanned u t.1 i ∧ Scanned u t.2 j ∧
      m.O.le i (m.h.size B) ∧ m.O.le j (m.h.size B) ∧
      issue g u H a b = pairScript g u a b i j := by
  obtain ⟨t,ht⟩ := h.total
  have ready := h.ready ht
  obtain ⟨i,hi,li⟩ := Scanned.existsScan u ready.left ready.leftSize hp
  obtain ⟨j,hj,lj⟩ := Scanned.existsScan u ready.right ready.rightSize hp
  refine ⟨t,ht,i,j,hi,hj,li,lj,?_⟩
  funext l r v
  apply propext
  constructor
  · rintro ⟨s,f,k,hk,x,hx,pair⟩
    cases h.single ht f
    cases hi.1.unique hk.1
    cases hj.1.unique hx.1
    exact pair
  · exact fun pair => ⟨_,ht,i,hi,j,hj,pair⟩

theorem Scanned.bind (hr : u.Readers Γ) {x : WFn m.h Γ} (hx : WordDef m Γ x)
    {F : Γ.X → m.D → Prop}
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {i : Fn Δ}, Num m.O Δ i → (∀ y, m.O.le (m.O.len (i y)) u.block) →
        Pred m.O Δ (fun y => F (r y) (i y))) :
    Pred m.O Γ (fun y => ∃ i, Scanned u (x y) i ∧ F y i) := by
  obtain ⟨c,hc,cap⟩ := hx.cap
  refine (hc.sharpEx (F := fun y i => Index m (x y) i ∧
    m.O.le (m.O.len i) u.block ∧ F y i) ?_).congr ?_
  · intro Δ r e i hi
    apply (((hx.lift e).isName.and ((hx.size.lift e).eqS hi.succ)).congr
      (Q := fun y => Index m (x (r y)) (i y)) (fun _ => Sharp.Names.Index.iff.symm)).and
    apply (hi.len.leS (hr.block.lift e)).guard
    let b := Δ.subExt (fun y => m.O.le (m.O.len (i y)) u.block)
    exact hf (e.comp b) (hi.lift b) (fun y => y.property)
  · intro y
    exact ⟨fun ⟨i,_,h,l,f⟩ => ⟨i,⟨h,l⟩,f⟩, fun ⟨i,⟨h,l⟩,f⟩ =>
      ⟨i,m.R.trans h.bound (m.h.len_mono (cap y)),h,l,f⟩⟩

theorem pair_read (g : Programs W) (hr : u.Readers Γ) {a b i j : Fn Γ}
    (ha : Num m.O Γ a) (hb : Num m.O Γ b) (hi : Num m.O Γ i) (hj : Num m.O Γ j)
    (li : ∀ y, m.O.le (m.O.len (i y)) u.block)
    (lj : ∀ y, m.O.le (m.O.len (j y)) u.block) :
    Dynamic m Γ (fun y => pairScript g u (a y) (b y) (i y) (j y)) := by
  have sum := hi.add hj
  have cap := (sum.add sum).succ
  have n := sum.len.succ
  apply Dynamic.group cap ha hb n ((Num.emb m.h Γ g.rate).mul n)
  · intro y
    rw [m.h.len_odd]
    exact m.R.refl _
  · exact g.dynamic hr.nameCap hr.block hr.side hi hj (fun y => ⟨u.names,li y,lj y⟩)

theorem issue_read (g : Programs W) (hr : u.Readers Γ) {a b : Fn Γ}
    (ha : Num m.O Γ a) (hb : Num m.O Γ b) {H : Γ.X → Request m → Prop}
    (h : Names.Reader m Γ H) :
    Dynamic m Γ (fun y => issue g u (H y) (a y) (b y)) := by
  intro Δ f e F hf
  refine (h e (F := fun y t => ∃ i, Scanned u t.1 i ∧ ∃ j, Scanned u t.2 j ∧
    ∃ l r v, pairScript g u (a (f y)) (b (f y)) i j l r v ∧ F y l r v) ?_).congr ?_
  · intro Θ k r x y hx hy
    apply Scanned.bind (hr.lift (e.comp r)) hx
    intro Ξ _ t i hi li
    let d := r.comp t
    apply Scanned.bind (hr.lift (e.comp d)) (hy.lift t)
    intro Ω w s j hj lj
    let c := d.comp s
    let l := e.comp c
    let self : Ext Ω Ω id := ⟨Nat.le_refl _,fun y => y⟩
    apply pair_read g (hr.lift l) (ha.lift l) (hb.lift l) (hi.lift s) hj
      (fun y => li (w y)) lj self
    intro Ψ _ b _ _ _ hl hr hv
    exact hf (c.comp b) hl hr hv
  · intro y
    constructor
    · rintro ⟨t,h,i,x,j,z,l,r,v,sc,p⟩
      exact ⟨l,r,v,⟨t,h,i,x,j,z,sc⟩,p⟩
    · rintro ⟨l,r,v,⟨t,h,i,x,j,z,sc⟩,p⟩
      exact ⟨t,h,i,x,j,z,l,r,v,sc,p⟩

end
end SIT.Sharp.Recast.Names
