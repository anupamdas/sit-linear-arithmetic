import SIT.FragCountDef

namespace SIT.FragCount
open FragDef Semantics FragBuss
variable {D : Type} {R : Ops D} {i : Nat} {Γ Δ : Ctx D} {r : Δ.X → Γ.X}
    {P : Γ.X → D → Prop}

def Test (R : Ops D) (Γ : Ctx D) (P : Γ.X → D → Prop) :=
  ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
    Num R Δ v → Both R Δ (fun y => P (r y) (v y))

theorem Test.lift (hp : Test R Γ P) (e : Ext Δ Γ r) : Test R Δ (fun y => P (r y)) :=
  fun f => hp (e.comp f)

/- A count bounded by its number of steps. The input t only provides a
large enough length bound. -/
open Classical in
structure Valid (H : R.Models i) (F : D → (D → Prop) → D → D) : Prop where
  value_zero (t : D) (P : D → Prop) : F t P R.zero = R.zero
  value_bound (t : D) (P : D → Prop) (d : D) : R.le (F t P d) d
  value_step {Γ : Ctx D} {σ : Val D} {x : Γ.X} {P : Γ.X → D → Prop}
    (hx : Γ.sat σ x) (hp : Test R Γ P) {t d : D} (hd : H.ring.LT d (R.len t)) :
    F t (P x) (R.succ d) = if P x d then R.succ (F t (P x) d) else F t (P x) d
  graph {Γ : Ctx D} {P : Γ.X → D → Prop} {t d b : Fn Γ}
    (ht : Num R Γ t) (hd : Num R Γ d) (hb : Num R Γ b) (hp : Test R Γ P) :
    Both R Γ (fun x => F (t x) (P x) (d x) = b x)

end SIT.FragCount
