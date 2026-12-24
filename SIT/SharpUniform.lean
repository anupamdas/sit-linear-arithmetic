import SIT.SharpWorld

/-!
# Bounded definability with common formulas in all level-zero worlds

The same closure calculus as FragU, but with all occurrences of a model
ranging over Sharp.World. This includes bounded witnesses in the proof
test, independently of the sharp induction used to produce them.
-/
namespace SIT.Sharp.Uniform
open FragBuss Semantics

structure Ctx where
  X : World → Type
  next : Nat
  sat : ∀ m, Val m.D → X m → Prop
  stable : ∀ {m σ x}, sat m σ x → ∀ i, next ≤ i → ∀ v, sat m (set σ i v) x

variable {Γ Δ Θ : Ctx}
abbrev Fn (Γ : Ctx) := ∀ m, Γ.X m → m.D
abbrev Rel (Γ : Ctx) := ∀ m, Γ.X m → Prop
abbrev Proj (Δ Γ : Ctx) := ∀ m, Δ.X m → Γ.X m
abbrev WFn (Γ : Ctx) := ∀ m, Γ.X m → m.R.Word

structure Ext (Δ Γ : Ctx) (r : Proj Δ Γ) : Prop where
  le : Γ.next ≤ Δ.next
  map : ∀ {m σ x}, Δ.sat m σ x → Γ.sat m σ (r m x)

variable {r : Proj Δ Γ} {s : Proj Θ Δ}
theorem Ext.comp (e : Ext Δ Γ r) (f : Ext Θ Δ s) : Ext Θ Γ (fun m x => r m (s m x)) :=
  ⟨Nat.le_trans e.le f.le,fun h => e.map (f.map h)⟩

def Ctx.push (Γ : Ctx) : Ctx where
  X m := Γ.X m × m.D
  next := Γ.next+1
  sat m σ x := Γ.sat m σ x.1 ∧ σ Γ.next = x.2
  stable := by
    intro m σ x h i hi v
    refine ⟨Γ.stable h.1 i (by omega) v,?_⟩
    rw [set_other (show Γ.next ≠ i by omega),h.2]

theorem Ctx.ext (Γ : Ctx) : Ext Γ.push Γ (fun _ => Prod.fst) :=
  ⟨Nat.le_succ _,fun h => h.1⟩

theorem Ctx.assign {m : World} {σ : Val m.D} {x : Γ.X m} (h : Γ.sat m σ x) (v : m.D) :
    Γ.push.sat m (set σ Γ.next v) (x,v) :=
  ⟨Γ.stable h _ (Nat.le_refl _) _, set_self _ _ _⟩

def Num (Γ : Ctx) (a : Fn Γ) : Prop :=
  ∃ t : Term, (∀ i, Γ.next ≤ i → t.omits i = true) ∧
    ∀ m σ x, Γ.sat m σ x → m.O.eval σ t = a m x

def Pred (Γ : Ctx) (P : Rel Γ) : Prop :=
  ∃ a : Formula, a.bounded = true ∧ ∀ m σ x, Γ.sat m σ x → (m.O.sat σ a ↔ P m x)

structure WNum (Γ : Ctx) (p : WFn Γ) : Prop where
  scale : Num Γ (fun m x => (p m x).scale)
  raw : Num Γ (fun m x => (p m x).raw)

variable {a b : Fn Γ} {P Q : Rel Γ} {p : WFn Γ}

theorem Num.lift (ha : Num Γ a) (e : Ext Δ Γ r) : Num Δ (fun m x => a m (r m x)) := by
  obtain ⟨t,f,h⟩ := ha
  exact ⟨t,fun i h => f i (Nat.le_trans e.le h),fun _ _ _ hx => h _ _ _ (e.map hx)⟩

theorem WNum.lift (hp : WNum Γ p) (e : Ext Δ Γ r) : WNum Δ (fun m x => p m (r m x)) :=
  ⟨hp.scale.lift e,hp.raw.lift e⟩

theorem Pred.lift (hp : Pred Γ P) (e : Ext Δ Γ r) : Pred Δ (fun m x => P m (r m x)) := by
  obtain ⟨t,f,h⟩ := hp
  exact ⟨t,f,fun _ _ _ hx => h _ _ _ (e.map hx)⟩

theorem Num.congr (ha : Num Γ a) (e : ∀ m x, a m x = b m x) : Num Γ b :=
  (show a = b from funext fun m => funext (e m)) ▸ ha

theorem Pred.congr (hp : Pred Γ P) (e : ∀ m x, P m x ↔ Q m x) : Pred Γ Q :=
  (show P = Q from funext fun m => funext fun x => propext (e m x)) ▸ hp

theorem Num.last (Γ : Ctx) : Num Γ.push (fun _ => Prod.snd) := by
  refine ⟨.var Γ.next,?_,fun _ _ _ h => h.2⟩
  intro j hj
  change Γ.next + 1 ≤ j at hj
  simp [Term.omits,show j ≠ Γ.next by omega]

theorem Num.zero (Γ : Ctx) : Num Γ (fun m _ => m.O.zero) :=
  ⟨.zero,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem Num.one (Γ : Ctx) : Num Γ (fun m _ => m.O.one) :=
  ⟨.one,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem Num.succ (ha : Num Γ a) :
    Num Γ (fun m x => m.O.succ (a m x)) := by
  obtain ⟨u,fu,hu⟩ := ha
  refine ⟨.succ u,fun i h => by simp [Term.omits,fu i h],?_⟩
  intro m σ x h
  simp only [Ops.eval,hu m σ x h]

theorem Num.half (ha : Num Γ a) :
    Num Γ (fun m x => m.O.half (a m x)) := by
  obtain ⟨u,fu,hu⟩ := ha
  refine ⟨.half u,fun i h => by simp [Term.omits,fu i h],?_⟩
  intro m σ x h
  simp only [Ops.eval,hu m σ x h]

theorem Num.len (ha : Num Γ a) :
    Num Γ (fun m x => m.O.len (a m x)) := by
  obtain ⟨u,fu,hu⟩ := ha
  refine ⟨.len u,fun i h => by simp [Term.omits,fu i h],?_⟩
  intro m σ x h
  simp only [Ops.eval,hu m σ x h]

theorem Num.msp (ha : Num Γ a) (hb : Num Γ b) :
    Num Γ (fun m x => m.O.msp (a m x) (b m x)) := by
  obtain ⟨u,fu,hu⟩ := ha
  obtain ⟨v,fv,hv⟩ := hb
  refine ⟨.msp u v,fun i h => by simp [Term.omits,fu i h,fv i h],?_⟩
  intro m σ x h
  simp only [Ops.eval,hu m σ x h,hv m σ x h]

theorem Num.mul (ha : Num Γ a) (hb : Num Γ b) :
    Num Γ (fun m x => m.O.mul (a m x) (b m x)) := by
  obtain ⟨u,fu,hu⟩ := ha
  obtain ⟨v,fv,hv⟩ := hb
  refine ⟨.mul u v,fun i h => by simp [Term.omits,fu i h,fv i h],?_⟩
  intro m σ x h
  simp only [Ops.eval,hu m σ x h,hv m σ x h]

theorem Num.add (ha : Num Γ a) (hb : Num Γ b) :
    Num Γ (fun m x => m.O.add (a m x) (b m x)) := by
  obtain ⟨u,fu,hu⟩ := ha
  obtain ⟨v,fv,hv⟩ := hb
  refine ⟨.add u v,fun i h => by simp [Term.omits,fu i h,fv i h],?_⟩
  intro m σ x h
  simp only [Ops.eval,hu m σ x h,hv m σ x h]

theorem Num.eq (ha : Num Γ a) (hb : Num Γ b) : Pred Γ (fun m x => a m x = b m x) := by
  obtain ⟨u,_,du⟩ := ha
  obtain ⟨v,_,dv⟩ := hb
  exact ⟨.eq u v,rfl,fun m σ x h => by rw [Ops.sat,du m σ x h,dv m σ x h]⟩

theorem Num.le (ha : Num Γ a) (hb : Num Γ b) : Pred Γ (fun m x => m.O.le (a m x) (b m x)) := by
  obtain ⟨u,_,du⟩ := ha
  obtain ⟨v,_,dv⟩ := hb
  exact ⟨.le u v,rfl,fun m σ x h => by rw [Ops.sat,du m σ x h,dv m σ x h]⟩

theorem Pred.imp (hp : Pred Γ P) (hq : Pred Γ Q) :
    Pred Γ (fun m x => P m x → Q m x) := by
  obtain ⟨u,hu,du⟩ := hp
  obtain ⟨v,hv,dv⟩ := hq
  refine ⟨.imp u v,by simp [Formula.bounded,hu,hv],?_⟩
  intro m σ x h
  by_cases e : P m x <;> simp [Ops.sat,du m σ x h,dv m σ x h,e]

theorem Pred.iff (hp : Pred Γ P) (hq : Pred Γ Q) :
    Pred Γ (fun m x => P m x ↔ Q m x) := by
  obtain ⟨u,hu,du⟩ := hp
  obtain ⟨v,hv,dv⟩ := hq
  refine ⟨.iff u v,by simp [Formula.bounded,hu,hv],?_⟩
  intro m σ x h
  by_cases e : P m x <;> simp [Ops.sat,du m σ x h,dv m σ x h,e]

theorem Pred.and (hp : Pred Γ P) (hq : Pred Γ Q) :
    Pred Γ (fun m x => P m x ∧ Q m x) := by
  obtain ⟨u,hu,du⟩ := hp
  obtain ⟨v,hv,dv⟩ := hq
  refine ⟨.neg (.imp u (.neg v)),by simp [Formula.bounded,hu,hv],?_⟩
  intro m σ x h
  by_cases e : P m x <;> simp [Ops.sat,du m σ x h,dv m σ x h,e]

theorem Pred.or (hp : Pred Γ P) (hq : Pred Γ Q) :
    Pred Γ (fun m x => P m x ∨ Q m x) := by
  obtain ⟨u,hu,du⟩ := hp
  obtain ⟨v,hv,dv⟩ := hq
  refine ⟨.imp (.neg u) v,by simp [Formula.bounded,hu,hv],?_⟩
  intro m σ x h
  by_cases e : P m x <;> simp [Ops.sat,du m σ x h,dv m σ x h,e]

theorem Pred.neg (hp : Pred Γ P) : Pred Γ (fun m x => ¬P m x) := by
  obtain ⟨u,hu,du⟩ := hp
  exact ⟨.neg u,hu,fun m σ x h => not_congr (du m σ x h)⟩

theorem Num.lt (ha : Num Γ a) (hb : Num Γ b) : Pred Γ (fun m x => m.R.LT (a m x) (b m x)) :=
  (hb.le ha).neg

theorem Num.radd (ha : Num Γ a) (hb : Num Γ b) :
    Num Γ (fun m x => m.R.addFn (a m x) (b m x)) :=
  (ha.add hb).congr fun m _ => (m.h.add_eq _ _).symm

theorem Num.rmul (ha : Num Γ a) (hb : Num Γ b) :
    Num Γ (fun m x => m.R.mulFn (a m x) (b m x)) :=
  (ha.mul hb).congr fun m _ => (m.h.mul_eq _ _).symm

theorem Num.emb (Γ : Ctx) (n : Nat) : Num Γ (fun m _ => m.R.emb n) := by
  induction n with
  | zero => exact (Num.zero Γ).congr fun m _ => m.h.emb_zero.symm
  | succ n ih => exact ih.succ.congr fun m _ => (m.R.succ n _).mpr rfl

theorem Num.power (ha : Num Γ a) (k : Nat) : Num Γ (fun m x => FragModal.power m.R (a m x) k) := by
  induction k with
  | zero => exact Num.emb Γ 1
  | succ k ih => exact ih.rmul ha

def Ctx.sub (Γ : Ctx) (P : Rel Γ) : Ctx where
  X m := Subtype (P m)
  next := Γ.next
  sat m σ x := Γ.sat m σ x.val
  stable := fun h => Γ.stable h

theorem Ctx.subExt (Γ : Ctx) (P : Rel Γ) : Ext (Γ.sub P) Γ (fun _ => Subtype.val) :=
  ⟨Nat.le_refl _,fun h => h⟩

theorem Pred.guard {P Q : Rel Γ} (hp : Pred Γ P)
    (hq : Pred (Γ.sub P) (fun m x => Q m x.val)) :
    Pred Γ (fun m x => P m x ∧ Q m x) := by
  obtain ⟨v,hv,dv⟩ := hq
  obtain ⟨u,hu,du⟩ := hp
  refine ⟨.neg (.imp u (.neg v)),by simp [Formula.bounded,hu,hv],?_⟩
  intro m σ x h
  by_cases p : P m x
  · have g := dv m σ ⟨x,p⟩ h
    change m.O.sat σ v ↔ Q m x at g
    simp [Ops.sat,du m σ x h,g,p]
  · simp [Ops.sat,du m σ x h,p]

variable {F : ∀ m, Γ.X m → m.D → Prop}

theorem Num.bind (ha : Num Γ a)
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num Δ v → Pred Δ (fun m x => F m (r m x) (v m x))) :
    Pred Γ (fun m x => ∃ v, m.O.le v (a m x) ∧ F m x v) := by
  obtain ⟨t,ft,dt⟩ := ha
  obtain ⟨u,hu,du⟩ := hf Γ.ext (Num.last Γ)
  refine ⟨.bex Γ.next t u,by simp [Formula.bounded,ft Γ.next (Nat.le_refl _),hu],?_⟩
  intro m σ x h
  simp only [Ops.sat,m.O.eval_set _ _ _ _ (ft Γ.next (Nat.le_refl _)),dt m σ x h,
    fun v => du m _ _ (Ctx.assign h v)]

theorem Num.each (ha : Num Γ a)
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num Δ v → Pred Δ (fun m x => F m (r m x) (v m x))) :
    Pred Γ (fun m x => ∀ v, m.O.le v (a m x) → F m x v) :=
  (ha.bind (F := fun m x v => ¬F m x v) (fun {_ _} e {_} hv => (hf e hv).neg)).neg.congr
    (fun _ _ => by simp)

open FragBuss Semantics

def twoInputs : Ctx where
  X m := m.D × m.D
  next := 2
  sat _ σ v := σ 0 = v.1 ∧ σ 1 = v.2
  stable := by
    intro m σ v h i hi d
    exact ⟨(set_other (by omega : 0 ≠ i) _ _).trans h.1,
      (set_other (by omega : 1 ≠ i) _ _).trans h.2⟩

theorem firstInput : Num twoInputs (fun _ => Prod.fst) :=
  ⟨.var 0,by intro j hj; change 2 ≤ j at hj; simp [Term.omits,show j ≠ 0 by omega],
    fun _ _ _ h => h.1⟩

theorem secondInput : Num twoInputs (fun _ => Prod.snd) :=
  ⟨.var 1,by intro j hj; change 2 ≤ j at hj; simp [Term.omits,show j ≠ 1 by omega],
    fun _ _ _ h => h.2⟩

theorem binary (P : ∀ m : World, m.D → m.D → Prop)
    (h : Pred twoInputs (fun m x => P m x.1 x.2)) :
    ∃ a : Formula, a.bounded = true ∧ ∀ m, DefinesTwo m.O (P m) a := by
  obtain ⟨a,ha,g⟩ := h
  refine ⟨a.trim twoSlots, Formula.trim_bounded _ ha, ?_⟩
  intro m
  refine ⟨Formula.trim_inScope _ _,?_⟩
  intro σ
  rw [m.O.sat_trim]
  exact g m _ (σ 0,σ 1) ⟨rfl,rfl⟩

end SIT.Sharp.Uniform
