import Bridge.DataRead
import SIT.SharpScript

/-!
# Certificate scripts over the sorted index

Each record owns a scaled copy of its interval, including its delimiter.
Equal source words may lead to several source witnesses, but give the
same endpoint pair. No allocation table of additional addresses is used.
-/
namespace SIT.Sharp.Recast.CertTape
variable [View]
open FragDef Semantics FragLengthGraph Slots Build
noncomputable section
variable {m : World} {p : m.R.Word} {Γ Δ : Ctx m.D} {d k : Nat}
    {W : List Nat} {u : Data p d W}

abbrev Rows (m : World) := m.D → m.D → Padded.Script m

def tape (u : Data p d W) (T : Rows m) : Padded.Script m := fun i j v =>
  ∃ a b s t, At p d u.z u.t a b s t ∧ T s t i j v

def Room (u : Data p d W) (k : Nat) (T : Rows m) :=
  ∀ a b s t, At p d u.z u.t a b s t →
    Padded.Layout m (m.O.mul (m.R.emb k) (m.O.succ t)) (T s t) ∧
    (∀ {i j v}, T s t i j v → m.O.le (m.O.mul (m.R.emb k) s) i)

def Reader (u : Data p d W) (Γ : Ctx m.D) (T : Rows m) :=
  ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
    ∀ {a b s t : Fn Δ}, Num m.O Δ a → Num m.O Δ b → Num m.O Δ s → Num m.O Δ t →
    (∀ y, At p d u.z u.t (a y) (b y) (s y) (t y)) →
    ∀ {F : Δ.X → m.D → m.D → m.R.Word → Prop},
      (∀ {Θ : Ctx m.D} {g : Θ.X → Δ.X}, Ext Θ Δ g →
        ∀ {i j : Fn Θ} {v : WFn m.h Θ}, Num m.O Θ i → Num m.O Θ j → WordDef m Θ v →
          Pred m.O Θ (fun y => F (g y) (i y) (j y) (v y))) →
      Pred m.O Δ (fun y => ∃ i j v, T (s y) (t y) i j v ∧ F y i j v)

variable {T : Rows m}

theorem Reader.lift (h : Reader u Γ T) {r : Δ.X → Γ.X} (e : Ext Δ Γ r) : Reader u Δ T :=
  fun {_ _} f {_ _ _ _} => h (e.comp f)

theorem layout (h : Room u k T) :
    Padded.Layout m (m.O.mul (m.R.emb k) (m.O.succ (cells p d))) (tape u T) := by
  constructor
  · rintro _ _ _ ⟨a,b,s,t,at₁,hv⟩
    exact (h _ _ _ _ at₁).1.fits hv
  · rintro _ _ _ ⟨a,b,s,t,at₁,hv⟩
    exact m.R.trans ((h _ _ _ _ at₁).1.bound hv) (at₁.bound m.h _)
  · rintro i j v i' j' v' ⟨a,b,s,t,at₁,hv⟩ ⟨a',b',s',t',at₂,hv'⟩
    have l := h _ _ _ _ at₁
    have r := h _ _ _ _ at₂
    by_cases le : m.O.le t' t
    · by_cases ge : m.O.le t t'
      · cases m.R.antisymm le ge
        cases at₁.2.2.1.unique m.h at₂.2.2.1
        exact l.1.separate hv hv'
      · have lt := u.sorted.disjoint m.h at₂.2.1 at₂.2.2 at₁.2.2 ge
        exact Or.inr (Or.inl (m.R.trans (r.1.bound hv')
          (m.R.trans (mul_l m.h _ (m.h.discrete.discrete lt)) (l.2 hv))))
    · have lt := u.sorted.disjoint m.h at₁.2.1 at₁.2.2 at₂.2.2 le
      exact Or.inl (m.R.trans (l.1.bound hv)
        (m.R.trans (mul_l m.h _ (m.h.discrete.discrete lt)) (r.2 hv')))

theorem someSlot (hr : u.Readers Γ) {F : Γ.X → m.D → m.D → m.D → m.D → Prop}
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {a b s t : Fn Δ}, Num m.O Δ a → Num m.O Δ b → Num m.O Δ s → Num m.O Δ t →
      (∀ y, At p d u.z u.t (a y) (b y) (s y) (t y)) →
      Pred m.O Δ (fun y => F (r y) (a y) (b y) (s y) (t y))) :
    Pred m.O Γ (fun y => ∃ a b s t, At p d u.z u.t a b s t ∧ F y a b s t) := by
  refine (hr.z.sharpEx (F := fun y a =>
    ∃ b, m.O.le b (m.O.len u.z) ∧ ∃ s, m.O.le s (m.O.len u.z) ∧
    ∃ t, m.O.le t (m.O.len u.z) ∧ At p d u.z u.t a b s t ∧ F y a b s t) ?_).congr ?_
  · intro Δ₁ _ e₁ a ha
    apply (hr.z.lift e₁).sharpEx
    intro Δ₂ r₂ e₂ b hb
    apply (hr.z.lift (e₁.comp e₂)).sharpEx
    intro Δ₃ r₃ e₃ s hs
    apply (hr.z.lift (e₁.comp (e₂.comp e₃))).sharpEx
    intro Δ₄ r₄ e₄ t ht
    let f := e₃.comp e₄
    let g := e₂.comp f
    let l := e₁.comp g
    have test := hr.atSlot l (ha.lift g) (hb.lift f) (hs.lift e₄) ht
    let j := Δ₄.subExt (fun y => At p d u.z u.t (a (r₂ (r₃ (r₄ y)))) (b (r₃ (r₄ y))) (s (r₄ y)) (t y))
    apply test.guard
    exact hf (l.comp j) (ha.lift (g.comp j)) (hb.lift (f.comp j)) (hs.lift (e₄.comp j))
      (ht.lift j) (fun y => y.property)
  · intro y
    constructor
    · rintro ⟨a,_,b,_,s,_,t,_,h,f⟩
      exact ⟨a,b,s,t,h,f⟩
    · rintro ⟨a,b,s,t,h,f⟩
      obtain ⟨ha,hb,hs,ht⟩ := h.bounds m.h u.sorted
      exact ⟨a,ha,b,hb,s,hs,t,ht,h,f⟩

theorem reader (hr : u.Readers Γ) (h : Reader u Γ T) : Padded.Reader m Γ (tape u T) := by
  intro Δ r e F hf
  refine (someSlot (hr.lift e) (F := fun y _ _ s t =>
    ∃ i j v, T s t i j v ∧ F y i j v) ?_).congr ?_
  · intro Θ g l _ _ _ _ ha hb hs ht at₁
    apply h (e.comp l) ha hb hs ht at₁ (F := fun y => F (g y))
    intro Ψ _ j _ _ _ hi hj hv
    exact hf (l.comp j) hi hj hv
  · intro y
    constructor
    · rintro ⟨a,b,s,t,at₁,i,j,v,tt,ff⟩
      exact ⟨i,j,v,⟨a,b,s,t,at₁,tt⟩,ff⟩
    · rintro ⟨i,j,v,⟨a,b,s,t,at₁,tt⟩,ff⟩
      exact ⟨a,b,s,t,at₁,i,j,v,tt,ff⟩

end
end SIT.Sharp.Recast.CertTape
