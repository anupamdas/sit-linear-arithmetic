import SIT.SharpScript
import SIT.SharpGridTape

/-! # Inserting a grid of constant-width rows at an arbitrary offset -/
namespace SIT.Sharp.Padded
open FragDef Semantics
variable {m : World} {Γ : Ctx m.D} {a n w z : m.D}
    {T : m.D → m.R.Word → Prop}

def grid (m : World) (a n w : m.D) (T : m.D → m.R.Word → Prop) : Script m :=
  fun i j v => ∃ s, m.R.LT s n ∧ T s v ∧ m.O.add a (m.O.mul s w) = i ∧
    m.O.add a (m.O.mul (m.O.succ s) w) = j

theorem grid_layout (plan : GridTape.Plan m n w T) (a : m.D) :
    Layout m (m.O.add a (m.O.mul n w)) (grid m a n w T) := by
  let h := m.h.discrete
  constructor
  · rintro _ _ _ ⟨s,lt,hv,rfl,rfl⟩
    rw [h.add_assoc,succ_mul m.h]
    exact add_l m.h a (add_l m.h _ (plan.fits lt hv))
  · rintro _ _ _ ⟨s,lt,_,_,rfl⟩
    exact add_l m.h a (h.mul_mono w (h.discrete lt))
  · rintro _ _ _ _ _ _ ⟨s,ls,sv,rfl,rfl⟩ ⟨t,lt,tu,rfl,rfl⟩
    by_cases le : m.O.le t s
    · by_cases ge : m.O.le s t
      · cases h.antisymm ge le
        exact Or.inr (Or.inr ⟨rfl,rfl,plan.single ls sv tu⟩)
      · exact Or.inr (Or.inl (add_l m.h a (h.mul_mono w (h.discrete ge))))
    · exact Or.inl (add_l m.h a (h.mul_mono w (h.discrete le)))

theorem grid_after {i j : m.D} {v : m.R.Word} (h : grid m a n w T i j v) :
    m.O.le a i := by
  obtain ⟨s,_,_,rfl,_⟩ := h
  exact le_add m.h .. 

theorem grid_reader (hz : Num m.O Γ (fun _ => z)) (ha : Num m.O Γ (fun _ => a))
    (hn : Num m.O Γ (fun _ => n)) (hw : Num m.O Γ (fun _ => w))
    (small : m.O.le n (m.O.len z)) (reader : GridTape.Reader m Γ T) :
    Reader m Γ (grid m a n w T) := by
  intro Δ f e F hF
  let lo := fun s => m.O.add a (m.O.mul s w)
  refine ((hz.lift e).sharpEx (F := fun y s => m.R.LT s n ∧
    ∃ v, T s v ∧ F y (lo s) (lo (m.O.succ s)) v) ?_).congr ?_
  · intro Θ g b s hs
    let h := e.comp b
    apply ((hn.lift h).leS hs).neg.and
    apply reader h hs (F := fun y v => F (g y) (lo (s y)) (lo (m.O.succ (s y))) v)
    intro Ψ _ l v hv
    have left := (ha.lift h).add (hs.mul (hw.lift h))
    have right := (ha.lift h).add (hs.succ.mul (hw.lift h))
    exact hF (b.comp l) (left.lift l) (right.lift l) hv
  · intro y
    constructor
    · rintro ⟨s,_,lt,v,t,g⟩
      exact ⟨_,_,v,⟨s,lt,t,rfl,rfl⟩,g⟩
    · rintro ⟨_,_,v,⟨s,lt,t,rfl,rfl⟩,g⟩
      exact ⟨s,m.R.trans (m.R.le_of_lt lt) small,lt,v,t,g⟩

end SIT.Sharp.Padded
