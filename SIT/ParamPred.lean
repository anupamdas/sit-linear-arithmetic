import SIT.Param
namespace SIT.Param
open Semantics Form

variable {Γ Δ : Ctx} {p q : Rel Γ}

theorem Pred.congr (hp : Pred Γ p) (e : ∀ m x, p m x ↔ q m x) : Pred Γ q :=
  (funext (fun m => funext (fun x => propext (e m x))) : p = q) ▸ hp

theorem Pred.neg (hp : Pred Γ p) : Pred Γ (fun m x => ¬ p m x) := by
  obtain ⟨a,w,v,t⟩ := hp
  exact ⟨a.neg,w,v, fun s σ x h => not_congr (t s σ x h)⟩

theorem Pred.imp (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun m x => p m x → q m x) := by
  obtain ⟨a,w,v,t⟩ := hp
  obtain ⟨b,w',v',t'⟩ := hq
  refine ⟨a.imp b,⟨w,w'⟩,fun i hi => ⟨v _ hi,v' _ hi⟩, ?_⟩
  intro s σ x h
  rw [Str.sat,t s σ x h,t' s σ x h]

theorem Pred.and (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun m x => p m x ∧ q m x) :=
  (hp.imp hq.neg).neg.congr (by intro m x; simp)

theorem Pred.or (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun m x => p m x ∨ q m x) :=
  (hp.neg.imp hq).congr (by intro m x; by_cases e : p m x <;> simp [e])

theorem Pred.iff (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun m x => p m x ↔ q m x) :=
  ((hp.imp hq).and (hq.imp hp)).congr (by intro m x; exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩)

def Ctx.push (Γ : Ctx) (i : Nat) : Ctx where
  X m := Γ.X m × m.D
  names := i :: Γ.names
  sat s σ x := Γ.sat s σ x.1 ∧ σ i = x.2
  localize h e := ⟨Γ.localize h.1 (fun j hj => e j (.tail _ hj)), (e i (by simp)).trans h.2⟩

theorem Ctx.extPush (Γ : Ctx) (i : Nat) : Ext (Γ.push i) Γ (fun _ x => x.1) :=
  ⟨fun _ h => .tail _ h, fun hx => hx.1⟩

theorem Ctx.numPush (Γ : Ctx) (i : Nat) : Num (Γ.push i) (fun _ x => x.2) := by
  intro j _
  refine ⟨Form.eq j i,True.intro,?_,?_⟩
  · intro k hk
    simp [push] at hk
    simp [Form.eq,Fresh,Atom.vars,hk]
  · intro s σ x hx
    change σ j = σ i ↔ _
    rw [hx.2]

theorem Ctx.update {s : Model} {σ : Val s.D}
    {x : Γ.X s} (h : Γ.sat s σ x) {i : Nat} (hi : i ∉ Γ.names) (d : s.D) :
    Γ.sat s (set σ i d) x :=
  Γ.localize h (fun j hk => set_other (j := j) (i := i) (fun he => hi (he ▸ hk)) _ _)

theorem Ctx.inj {s : Model} {σ : Val s.D}
    {x : Γ.X s} (h : Γ.sat s σ x) {i : Nat} (hi : i ∉ Γ.names) (n : s.D) :
    (Γ.push i).sat s (set σ i n) (x,n) :=
  ⟨Ctx.update h hi _, set_self ..⟩

theorem Pred.ex {p : ∀ m, Γ.X m → m.D → Prop}
    (hp : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r →
      ∀ {a : Fun Δ}, Num Δ a → Pred Δ (fun m x => p m (r m x) (a m x))) :
    Pred Γ (fun m x => ∃ i, p m x i) := by
  let i := DSL.spare Γ.names
  have hi : i ∉ Γ.names := DSL.spare_not_mem _
  obtain ⟨a,wa,va,ta⟩ := hp (Γ.extPush i) (Γ.numPush i)
  refine ⟨Form.ex i a, wa, ?_, ?_⟩
  · intro j hj
    by_cases e : j = i
    · exact .inl e
    · exact .inr (va _ (by simp [Ctx.push,e,hj]))
  · intro m σ x h
    rw [Str.sat_ex]
    exact exists_congr fun d => ta m _ _ (Ctx.inj h hi d)

theorem Pred.all {p : ∀ m, Γ.X m → m.D → Prop}
    (hp : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r →
      ∀ {a : Fun Δ}, Num Δ a → Pred Δ (fun m x => p m (r m x) (a m x))) :
    Pred Γ (fun m x => ∀ i, p m x i) :=
  (Pred.ex (p := fun m x i => ¬ p m x i) (by intro Δ r h a he; exact (hp h he).neg)).neg.congr
    (by intro m x; simp)

end SIT.Param
