import SIT.FragBussRing

/-!
# Local definability inside an arbitrary smash-free model

Closure calculus for the non-strict first level. A context assigns the
free parameters of a formula, reserving a fresh tail of variable names.
Definability at one sign suffices for induction. Two signs permit tests,
including universal and existential scans over positions. No choice of
a simultaneous list of witnesses occurs in the sharp universal rule.
-/
namespace SIT.FragDef
open FragBuss Semantics

structure Ctx (D : Type) where
  X : Type
  next : Nat
  sat : Val D → X → Prop
  stable : ∀ {σ x}, sat σ x → ∀ i, next ≤ i → ∀ v, sat (set σ i v) x

variable {D : Type} {R : Ops D} {Γ Δ Θ : Ctx D}
abbrev Fn (Γ : Ctx D) := Γ.X → D
abbrev Rel (Γ : Ctx D) := Γ.X → Prop

structure Ext (Δ Γ : Ctx D) (r : Δ.X → Γ.X) : Prop where
  le : Γ.next ≤ Δ.next
  map : ∀ {σ x}, Δ.sat σ x → Γ.sat σ (r x)

variable {r : Δ.X → Γ.X} {s : Θ.X → Δ.X}
theorem Ext.comp (e : Ext Δ Γ r) (f : Ext Θ Δ s) : Ext Θ Γ (fun x => r (s x)) :=
  ⟨Nat.le_trans e.le f.le,fun h => e.map (f.map h)⟩

def Ctx.push (Γ : Ctx D) : Ctx D where
  X := Γ.X × D
  next := Γ.next+1
  sat σ x := Γ.sat σ x.1 ∧ σ Γ.next = x.2
  stable := by
    intro σ x h i hi v
    refine ⟨Γ.stable h.1 i (by omega) v,?_⟩
    rw [set_other (show Γ.next ≠ i by omega),h.2]

theorem Ctx.ext (Γ : Ctx D) : Ext Γ.push Γ Prod.fst :=
  ⟨Nat.le_succ _,fun h => h.1⟩

theorem Ctx.assign {σ : Val D} {x : Γ.X} (h : Γ.sat σ x) (v : D) :
    Γ.push.sat (set σ Γ.next v) (x,v) :=
  ⟨Γ.stable h _ (Nat.le_refl _) _, set_self _ _ _⟩

def Num (R : Ops D) (Γ : Ctx D) (a : Fn Γ) : Prop :=
  ∃ t : Term, (∀ i, Γ.next ≤ i → t.omits i = true) ∧
    ∀ σ x, Γ.sat σ x → R.eval σ t = a x

def Sig (R : Ops D) (Γ : Ctx D) (P : Rel Γ) : Prop :=
  ∃ a : Formula, a.test 1 = true ∧ ∀ σ x, Γ.sat σ x → (R.sat σ a ↔ P x)

structure Both (R : Ops D) (Γ : Ctx D) (P : Rel Γ) : Prop where
  yes : Sig R Γ P
  no : Sig R Γ (fun x => ¬ P x)

variable {a b : Fn Γ} {P Q : Rel Γ}

theorem Num.lift (ha : Num R Γ a) (e : Ext Δ Γ r) : Num R Δ (fun x => a (r x)) := by
  obtain ⟨t,f,h⟩ := ha
  exact ⟨t,fun _ hi => f _ (Nat.le_trans e.le hi),fun _ _ hx => h _ _ (e.map hx)⟩

theorem Num.last (R : Ops D) (Γ : Ctx D) : Num R Γ.push Prod.snd := by
  refine ⟨.var Γ.next,?_,fun _ _ h => h.2⟩
  intro i hi
  change Γ.next + 1 ≤ i at hi
  simp [Term.omits,show i ≠ Γ.next by omega]

theorem Num.zero (R : Ops D) (Γ : Ctx D) : Num R Γ (fun _ => R.zero) :=
  ⟨.zero,fun _ _ => rfl,fun _ _ _ => rfl⟩
theorem Num.one (R : Ops D) (Γ : Ctx D) : Num R Γ (fun _ => R.one) :=
  ⟨.one,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Num.succ (ha : Num R Γ a) :
    Num R Γ (fun x => R.succ (a x)) := by
  obtain ⟨u,fu,hu⟩ := ha
  refine ⟨.succ u,fun i h => by simp [Term.omits,fu i h],?_⟩
  intro σ x h
  simp only [Ops.eval,hu σ x h]

theorem Num.half (ha : Num R Γ a) :
    Num R Γ (fun x => R.half (a x)) := by
  obtain ⟨u,fu,hu⟩ := ha
  refine ⟨.half u,fun i h => by simp [Term.omits,fu i h],?_⟩
  intro σ x h
  simp only [Ops.eval,hu σ x h]

theorem Num.len (ha : Num R Γ a) :
    Num R Γ (fun x => R.len (a x)) := by
  obtain ⟨u,fu,hu⟩ := ha
  refine ⟨.len u,fun i h => by simp [Term.omits,fu i h],?_⟩
  intro σ x h
  simp only [Ops.eval,hu σ x h]

theorem Num.mul (ha : Num R Γ a) (hb : Num R Γ b) :
    Num R Γ (fun x => R.mul (a x) (b x)) := by
  obtain ⟨u,fu,hu⟩ := ha
  obtain ⟨v,fv,hv⟩ := hb
  refine ⟨.mul u v,fun i h => by simp [Term.omits,fu i h,fv i h],?_⟩
  intro σ x h
  simp only [Ops.eval,hu σ x h,hv σ x h]

theorem Num.add (ha : Num R Γ a) (hb : Num R Γ b) :
    Num R Γ (fun x => R.add (a x) (b x)) := by
  obtain ⟨u,fu,hu⟩ := ha
  obtain ⟨v,fv,hv⟩ := hb
  refine ⟨.add u v,fun i h => by simp [Term.omits,fu i h,fv i h],?_⟩
  intro σ x h
  simp only [Ops.eval,hu σ x h,hv σ x h]

theorem Sig.lift (hp : Sig R Γ P) (e : Ext Δ Γ r) : Sig R Δ (fun x => P (r x)) := by
  obtain ⟨u,f,h⟩ := hp
  exact ⟨u,f,fun _ _ hx => h _ _ (e.map hx)⟩

theorem Sig.congr (hp : Sig R Γ P) (h : ∀ x, P x ↔ Q x) : Sig R Γ Q :=
  (show P = Q from funext fun x => propext (h x)) ▸ hp

theorem Both.congr (hp : Both R Γ P) (h : ∀ x, P x ↔ Q x) : Both R Γ Q :=
  (show P = Q from funext fun x => propext (h x)) ▸ hp

theorem Both.lift (hp : Both R Γ P) (e : Ext Δ Γ r) : Both R Δ (fun x => P (r x)) :=
  ⟨hp.yes.lift e,hp.no.lift e⟩

theorem Both.neg (hp : Both R Γ P) : Both R Γ (fun x => ¬ P x) :=
  ⟨hp.no,hp.yes.congr (fun _ => by simp)⟩

theorem Sig.and (hp : Sig R Γ P) (hq : Sig R Γ Q) : Sig R Γ (fun x => P x ∧ Q x) := by
  obtain ⟨u,hu,du⟩ := hp
  obtain ⟨v,hv,dv⟩ := hq
  rw [Formula.test_iff] at hu hv
  refine ⟨.neg (.imp u (.neg v)),Formula.test_iff.mpr ⟨?_,?_⟩,?_⟩
  · simp [Formula.bounded,hu.1,hv.1]
  · exact Nat.max_le.mpr ⟨hu.2,hv.2⟩
  · intro σ x h
    classical
    simp [Ops.sat,du σ x h,dv σ x h]

theorem Sig.or (hp : Sig R Γ P) (hq : Sig R Γ Q) : Sig R Γ (fun x => P x ∨ Q x) := by
  obtain ⟨u,hu,du⟩ := hp
  obtain ⟨v,hv,dv⟩ := hq
  rw [Formula.test_iff] at hu hv
  refine ⟨.imp (.neg u) v,Formula.test_iff.mpr ⟨?_,?_⟩,?_⟩
  · simp [Formula.bounded,hu.1,hv.1]
  · exact Nat.max_le.mpr ⟨hu.2,hv.2⟩
  · intro σ x h
    rw [Ops.sat,Ops.sat,du σ x h,dv σ x h]
    by_cases h : P x <;> simp [h]

theorem Both.and (hp : Both R Γ P) (hq : Both R Γ Q) : Both R Γ (fun x => P x ∧ Q x) :=
  ⟨hp.yes.and hq.yes,(hp.no.or hq.no).congr (fun x => by by_cases h : P x <;> simp [h])⟩

theorem Both.or (hp : Both R Γ P) (hq : Both R Γ Q) : Both R Γ (fun x => P x ∨ Q x) :=
  ⟨hp.yes.or hq.yes,(hp.no.and hq.no).congr (fun _ => not_or.symm)⟩

theorem Both.imp (hp : Both R Γ P) (hq : Both R Γ Q) : Both R Γ (fun x => P x → Q x) :=
  (hp.neg.or hq).congr (fun x => by by_cases h : P x <;> simp [h])

theorem Both.iff (hp : Both R Γ P) (hq : Both R Γ Q) : Both R Γ (fun x => P x ↔ Q x) :=
  ((hp.imp hq).and (hq.imp hp)).congr (fun _ => iff_iff_implies_and_implies.symm)

theorem Num.eq (ha : Num R Γ a) (hb : Num R Γ b) : Both R Γ (fun x => a x = b x) := by
  obtain ⟨u,_,du⟩ := ha
  obtain ⟨v,_,dv⟩ := hb
  exact ⟨⟨.eq u v,rfl,fun σ x h => by rw [Ops.sat,du σ x h,dv σ x h]⟩,
    ⟨.neg (.eq u v),rfl,fun σ x h => by rw [Ops.sat,Ops.sat,du σ x h,dv σ x h]⟩⟩

theorem Num.le (ha : Num R Γ a) (hb : Num R Γ b) : Both R Γ (fun x => R.le (a x) (b x)) := by
  obtain ⟨u,_,du⟩ := ha
  obtain ⟨v,_,dv⟩ := hb
  exact ⟨⟨.le u v,rfl,fun σ x h => by rw [Ops.sat,du σ x h,dv σ x h]⟩,
    ⟨.neg (.le u v),rfl,fun σ x h => by rw [Ops.sat,Ops.sat,du σ x h,dv σ x h]⟩⟩

variable {F : Γ.X → D → Prop}

theorem Num.bex (ha : Num R Γ a)
    (hf : Sig R Γ.push (fun x => F x.1 x.2)) :
    Sig R Γ (fun x => ∃ v, R.le v (a x) ∧ F x v) := by
  obtain ⟨u,fr,du⟩ := ha
  obtain ⟨v,hv,dv⟩ := hf
  have fm := fr Γ.next (Nat.le_refl _)
  rw [Formula.test_iff] at hv
  refine ⟨.bex Γ.next u v,Formula.test_iff.mpr ⟨by simp [Formula.bounded,fm,hv.1],?_⟩,?_⟩
  · rw [Formula.rank]
    split
    · exact hv.2
    · exact Nat.max_le.mpr ⟨Nat.le_refl _,hv.2⟩
  · intro σ x h
    rw [Ops.sat]
    apply exists_congr
    intro w
    rw [R.eval_set _ _ _ _ fm,du σ x h]
    exact and_congr_right (fun _ => dv _ _ (Ctx.assign h w))

theorem Num.allPos (ha : Num R Γ a)
    (hf : Sig R Γ.push (fun x => F x.1 x.2)) :
    Sig R Γ (fun x => ∀ v, R.le v (R.len (a x)) → F x v) := by
  obtain ⟨u,fr,du⟩ := ha
  obtain ⟨v,hv,dv⟩ := hf
  have fm := fr Γ.next (Nat.le_refl _)
  refine ⟨.ball Γ.next (.len u) v,(Formula.sharp_all fm).trans hv,?_⟩
  intro σ x h
  rw [Ops.sat]
  apply forall_congr'
  intro w
  rw [Ops.eval,R.eval_set _ _ _ _ fm,du σ x h]
  exact forall_congr' (fun _ => dv _ _ (Ctx.assign h w))

theorem Num.scan (ha : Num R Γ a)
    (hf : Both R Γ.push (fun x => F x.1 x.2)) :
    Both R Γ (fun x => ∀ v, R.le v (R.len (a x)) → F x v) := by
  refine ⟨ha.allPos hf.yes, ?_⟩
  exact (ha.len.bex (F := fun x v => ¬ F x v) hf.no).congr (fun x => by simp)

theorem Num.find (ha : Num R Γ a)
    (hf : Both R Γ.push (fun x => F x.1 x.2)) :
    Both R Γ (fun x => ∃ v, R.le v (R.len (a x)) ∧ F x v) := by
  refine ⟨ha.len.bex hf.yes, ?_⟩
  exact (ha.allPos (F := fun x v => ¬ F x v) hf.no).congr (fun x => by simp)

theorem induct {i} (H : R.Models i) (hi : 1 ≤ i) {σ : Val D} {x : Γ.X}
    (hx : Γ.sat σ x) (hf : Sig R Γ.push (fun y => F y.1 y.2))
    (start : F x R.zero) (step : ∀ j, F x j → F x (R.succ j)) : ∀ j, F x j := by
  obtain ⟨a,ha,da⟩ := hf
  have eqv (v) := da _ _ (Ctx.assign hx v)
  exact fun j => (eqv j).mp (H.ind a (Formula.mono hi ha) Γ.next σ ((eqv _).mpr start)
    (fun v h => (eqv _).mpr (step v ((eqv _).mp h))) j)
end SIT.FragDef
