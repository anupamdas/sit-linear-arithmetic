import SIT.WordParam
import SIT.Local

/-!
# Uniform bounded definitions in the relational language

A single formula must work at every input in every model. Variables
denoting the bounds and any parameters are supplied by the same
context. A specialization to a single model is available for induction.
-/
namespace SIT.UniformB

open Semantics Form
open Param (Model Ctx Ext Proj Rel Fun WFun)

def Pred (Γ : Ctx) (p : Rel Γ) : Prop :=
  ∃ a : Fm, a.bounded = true ∧ 1 ∉ a.vars ∧ (∀ i, i ∉ Γ.names → a.Fresh i) ∧
    ∀ m σ x, Γ.sat m σ x → (m.M.sat σ a ↔ p m x)

def Num (Γ : Ctx) (f : Fun Γ) : Prop :=
  ∃ i ∈ Γ.names, i ≠ 1 ∧ ∀ m σ x, Γ.sat m σ x → σ i = f m x

variable {Γ Δ : Ctx} {r : Proj Δ Γ} {p q : Rel Γ} {a b c n k : Fun Γ}

def specialize (m : Model) (Γ : Ctx) : Local.Ctx m where
  X := Γ.X m
  names := Γ.names
  sat := Γ.sat m
  localize h e := Γ.localize h e

theorem Pred.specialize (h : Pred Γ p) (m : Model) :
    Local.Pred (UniformB.specialize m Γ) (p m) := by
  obtain ⟨a,w,u,v,t⟩ := h
  exact ⟨a,w,u,v,t m⟩

theorem Num.specialize (h : Num Γ a) (m : Model) :
    Local.Num (UniformB.specialize m Γ) (a m) := by
  obtain ⟨i,hi,e,t⟩ := h
  exact ⟨i,hi,e,t m⟩

theorem Num.lift (ha : Num Γ a) (h : Ext Δ Γ r) : Num Δ (fun m x => a m (r m x)) := by
  obtain ⟨i,hi,e,t⟩ := ha
  exact ⟨i,h.sub i hi,e,fun _ _ _ he => t _ _ _ (h.map he)⟩

theorem Pred.lift (ha : Pred Γ p) (h : Ext Δ Γ r) : Pred Δ (fun m x => p m (r m x)) := by
  obtain ⟨f,w,u,v,t⟩ := ha
  exact ⟨f,w,u,fun i hi => v _ (fun e => hi (h.sub i e)),fun _ _ _ he => t _ _ _ (h.map he)⟩

theorem Num.eq (ha : Num Γ a) (hb : Num Γ b) :
    Pred Γ (fun m x => a m x = b m x) := by
  obtain ⟨i, hi, fi, ai⟩ := ha
  obtain ⟨j, hj, fj, bj⟩ := hb
  refine ⟨.atom (.eq i j), rfl, ?_, ?_, ?_⟩
  · simp [vars, Atom.vars, Ne.symm fi, Ne.symm fj]
  · intro k hk
    simp [Fresh, Atom.vars, show k ≠ i from fun e => hk (e ▸ hi),
      show k ≠ j from fun e => hk (e ▸ hj)]
  · intro m σ x hx
    simp only [Str.sat, Str.atomic, ai m σ x hx, bj m σ x hx]

theorem Num.le (ha : Num Γ a) (hb : Num Γ b) :
    Pred Γ (fun m x => m.M.le (a m x) (b m x)) := by
  obtain ⟨i, hi, fi, ai⟩ := ha
  obtain ⟨j, hj, fj, bj⟩ := hb
  refine ⟨.atom (.le i j), rfl, ?_, ?_, ?_⟩
  · simp [vars, Atom.vars, Ne.symm fi, Ne.symm fj]
  · intro k hk
    simp [Fresh, Atom.vars, show k ≠ i from fun e => hk (e ▸ hi),
      show k ≠ j from fun e => hk (e ▸ hj)]
  · intro m σ x hx
    simp only [Str.sat, Str.atomic, ai m σ x hx, bj m σ x hx]

theorem Num.add (ha : Num Γ a) (hb : Num Γ b) (hc : Num Γ c) :
    Pred Γ (fun m x => m.R.addFn (a m x) (b m x) = c m x) := by
  obtain ⟨i, hi, fi, ai⟩ := ha
  obtain ⟨j, hj, fj, bj⟩ := hb
  obtain ⟨k, hk, fk, ck⟩ := hc
  refine ⟨.atom (.add i j k), rfl, ?_, ?_, ?_⟩
  · simp [vars, Atom.vars, Ne.symm fi, Ne.symm fj, Ne.symm fk]
  · intro l hl
    simp [Fresh, Atom.vars, show l ≠ i from fun e => hl (e ▸ hi),
      show l ≠ j from fun e => hl (e ▸ hj), show l ≠ k from fun e => hl (e ▸ hk)]
  · intro m σ x hx
    simp only [Str.sat, Str.atomic, ai m σ x hx, bj m σ x hx, ck m σ x hx, m.R.add_iff]

theorem Num.mul (ha : Num Γ a) (hb : Num Γ b) (hc : Num Γ c) :
    Pred Γ (fun m x => m.R.mulFn (a m x) (b m x) = c m x) := by
  obtain ⟨i, hi, fi, ai⟩ := ha
  obtain ⟨j, hj, fj, bj⟩ := hb
  obtain ⟨k, hk, fk, ck⟩ := hc
  refine ⟨.atom (.mul i j k), rfl, ?_, ?_, ?_⟩
  · simp [vars, Atom.vars, Ne.symm fi, Ne.symm fj, Ne.symm fk]
  · intro l hl
    simp [Fresh, Atom.vars, show l ≠ i from fun e => hl (e ▸ hi),
      show l ≠ j from fun e => hl (e ▸ hj), show l ≠ k from fun e => hl (e ▸ hk)]
  · intro m σ x hx
    simp only [Str.sat, Str.atomic, ai m σ x hx, bj m σ x hx, ck m σ x hx, m.R.mul_iff]

theorem Num.zero (ha : Num Γ a) : Pred Γ (fun m x => a m x = m.R.emb 0) := by
  obtain ⟨i, hi, fi, ai⟩ := ha
  refine ⟨.atom (.zero i), rfl, ?_, ?_, ?_⟩
  · simp [vars, Atom.vars, Ne.symm fi]
  · intro k hk
    simp [Fresh, Atom.vars, show k ≠ i from fun e => hk (e ▸ hi)]
  · intro m σ x hx
    simp only [Str.sat, Str.atomic, ai m σ x hx, m.R.zero]

theorem Pred.congr (hp : Pred Γ p) (e : ∀ m x, p m x ↔ q m x) : Pred Γ q :=
  (funext (fun m => funext (fun x => propext (e m x))) : p = q) ▸ hp

theorem Pred.neg (hp : Pred Γ p) : Pred Γ (fun m x => ¬ p m x) := by
  obtain ⟨a,w,u,v,t⟩ := hp
  exact ⟨a.neg,w,u,v, fun s σ x h => not_congr (t s σ x h)⟩

theorem Pred.imp (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun m x => p m x → q m x) := by
  obtain ⟨a,w,u,v,t⟩ := hp
  obtain ⟨b,w',u',v',t'⟩ := hq
  refine ⟨a.imp b, by simp [bounded,w,w'], by simp [vars,u,u'],fun i hi => ⟨v _ hi,v' _ hi⟩, ?_⟩
  intro s σ x h
  rw [Str.sat,t s σ x h,t' s σ x h]

theorem Pred.and (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun m x => p m x ∧ q m x) :=
  (hp.imp hq.neg).neg.congr (by intro m x; simp)

theorem Pred.or (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun m x => p m x ∨ q m x) :=
  (hp.neg.imp hq).congr (by intro m x; by_cases e : p m x <;> simp [e])

theorem Pred.iff (hp : Pred Γ p) (hq : Pred Γ q) : Pred Γ (fun m x => p m x ↔ q m x) :=
  ((hp.imp hq).and (hq.imp hp)).congr (by intro m x; exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩)


theorem Num.lt (hn : Num Γ n) (hk : Num Γ k) :
    Pred Γ (fun m x => m.R.LT (n m x) (k m x)) := (hk.le hn).neg

theorem Num.ne (hn : Num Γ n) (hk : Num Γ k) :
    Pred Γ (fun m x => n m x ≠ k m x) := (hn.eq hk).neg

theorem numPush (Γ : Ctx) (i : Nat) (hi : i ≠ 1) :
    Num (Γ.push i) (fun _ x => x.2) :=
  ⟨i,.head _,hi,fun _ _ _ h => h.2⟩

theorem Pred.ball (hn : Num Γ n) {p : ∀ m, Γ.X m → m.D → Prop}
    (hp : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r →
      ∀ {a : Fun Δ}, Num Δ a → Pred Δ (fun m x => p m (r m x) (a m x))) :
    Pred Γ (fun m x => ∀ i, m.M.le i (n m x) → p m x i) := by
  obtain ⟨j,hj,hj1,tj⟩ := hn
  let i := DSL.spare (1 :: Γ.names)
  have hi : i ∉ 1 :: Γ.names := DSL.spare_not_mem _
  simp only [List.mem_cons,not_or] at hi
  have hij : i ≠ j := fun e => hi.2 (e.symm ▸ hj)
  obtain ⟨a,w,u,v,t⟩ := hp (Γ.extPush i) (numPush Γ i hi.1)
  refine ⟨bd i j a, by simp [bounded,hij,w], ?_, ?_, ?_⟩
  · simp [vars,Ne.symm hi.1,Ne.symm hj1,u]
  · intro l hl
    refine ⟨fun e => hl (e.symm ▸ hj),?_⟩
    by_cases he : l = i
    · exact .inl he
    · exact .inr (v _ (by simp [Ctx.push,he,hl]))
  · intro m σ x h
    rw [Str.sat]
    apply forall_congr'
    intro d
    rw [set_other hij.symm, tj _ _ _ h,t _ _ _ (Ctx.inj h hi.2 d)]

theorem Pred.bex (hn : Num Γ n) {p : ∀ m, Γ.X m → m.D → Prop}
    (hp : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r →
      ∀ {a : Fun Δ}, Num Δ a → Pred Δ (fun m x => p m (r m x) (a m x))) :
    Pred Γ (fun m x => ∃ i, m.M.le i (n m x) ∧ p m x i) :=
  (Pred.ball hn (p := fun m x i => ¬ p m x i) (by intro Δ r h a he; exact (hp h he).neg)).neg.congr
    (by intro m x; simp)

end SIT.UniformB
