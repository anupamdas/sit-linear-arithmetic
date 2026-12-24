import SIT.FragDefFun
import SIT.FragMSPRec

/-!
A sharp local definability calculus. The same syntactic witness has rank
zero at both signs. No induction hypothesis about quantified witnesses
outside length bounds enters this interface.
-/
namespace SIT
open FragBuss FragDef Semantics
namespace Sharp
variable {D : Type} {R : Ops D} {Γ Δ : Ctx D}
    {r : Δ.X → Γ.X} {P Q : Rel Γ}

def Pred (R : Ops D) (Γ : Ctx D) (P : Rel Γ) : Prop :=
  ∃ a : Formula, a.bounded = true ∧ a.rank = FragRank.Ranks.atom ∧
    ∀ σ x, Γ.sat σ x → (R.sat σ a ↔ P x)

theorem Pred.congr (hp : Pred R Γ P) (h : ∀ x, P x ↔ Q x) : Pred R Γ Q :=
  (show P = Q from funext fun x => propext (h x)) ▸ hp

theorem Pred.lift (hp : Pred R Γ P) (e : Ext Δ Γ r) : Pred R Δ (fun x => P (r x)) := by
  obtain ⟨a,b,c,d⟩ := hp
  exact ⟨a,b,c,fun _ _ h => d _ _ (e.map h)⟩

theorem Pred.neg (hp : Pred R Γ P) : Pred R Γ (fun x => ¬ P x) := by
  obtain ⟨a,b,c,d⟩ := hp
  exact ⟨.neg a,b,by rw [Formula.rank,c]; rfl,fun σ x h => not_congr (d σ x h)⟩

theorem Pred.imp (hp : Pred R Γ P) (hq : Pred R Γ Q) : Pred R Γ (fun x => P x → Q x) := by
  obtain ⟨a,b,c,d⟩ := hp
  obtain ⟨u,f,g,l⟩ := hq
  exact ⟨.imp a u,by simp [Formula.bounded,b,f],by rw [Formula.rank,c,g]; rfl,
    fun σ x h => imp_congr (d σ x h) (l σ x h)⟩

theorem Pred.and (hp : Pred R Γ P) (hq : Pred R Γ Q) : Pred R Γ (fun x => P x ∧ Q x) :=
  (hp.imp hq.neg).neg.congr (fun _ => by simp)

theorem Pred.or (hp : Pred R Γ P) (hq : Pred R Γ Q) : Pred R Γ (fun x => P x ∨ Q x) :=
  (hp.neg.imp hq).congr fun x => by by_cases h : P x <;> simp [h]

theorem Pred.iff (hp : Pred R Γ P) (hq : Pred R Γ Q) : Pred R Γ (fun x => P x ↔ Q x) :=
  ((hp.imp hq).and (hq.imp hp)).congr (fun _ => iff_iff_implies_and_implies.symm)

theorem Pred.guard (hp : Pred R Γ P) (hq : Pred R (Γ.sub P) (fun x => Q x.val)) :
    Pred R Γ (fun x => P x ∧ Q x) := by
  obtain ⟨a,b,c,d⟩ := hp
  obtain ⟨u,f,g,l⟩ := hq
  refine ⟨.neg (.imp a (.neg u)),by simp [Formula.bounded,b,f],
    by simp only [Formula.rank,c,g]; rfl,?_⟩
  intro σ x h
  by_cases v : P x
  · have e : R.sat σ u ↔ Q x := l σ ⟨x,v⟩ h
    simp [Ops.sat,d σ x h,v,e]
  · simp [Ops.sat,d σ x h,v]

theorem Pred.test (hp : Pred R Γ P) : ∃ a : Formula, a.test 0 = true ∧
    ∀ σ x, Γ.sat σ x → (R.sat σ a ↔ P x) := by
  obtain ⟨a,b,c,d⟩ := hp
  exact ⟨a,Formula.test_iff.mpr ⟨b,by rw [c]; exact Nat.le_refl _⟩,d⟩

end Sharp

namespace FragDef.Num
open Sharp
variable {D : Type} {R : Ops D} {Γ : Ctx D} {a b : Fn Γ}

theorem msp (ha : Num R Γ a) (hb : Num R Γ b) :
    Num R Γ (fun x => R.msp (a x) (b x)) := by
  obtain ⟨u,fu,hu⟩ := ha
  obtain ⟨v,fv,hv⟩ := hb
  refine ⟨.msp u v,fun i h => by simp [Term.omits,fu i h,fv i h],?_⟩
  intro σ x h
  simp only [Ops.eval,hu σ x h,hv σ x h]

theorem leS (ha : Num R Γ a) (hb : Num R Γ b) : Pred R Γ (fun x => R.le (a x) (b x)) := by
  obtain ⟨u,_,du⟩ := ha
  obtain ⟨v,_,dv⟩ := hb
  exact ⟨.le u v,rfl,rfl,fun σ x h => by rw [Ops.sat,du σ x h,dv σ x h]⟩

theorem eqS (ha : Num R Γ a) (hb : Num R Γ b) : Pred R Γ (fun x => a x = b x) := by
  obtain ⟨u,_,du⟩ := ha
  obtain ⟨v,_,dv⟩ := hb
  exact ⟨.eq u v,rfl,rfl,fun σ x h => by rw [Ops.sat,du σ x h,dv σ x h]⟩

variable {F : Γ.X → D → Prop}
theorem sharpAll (ha : Num R Γ a)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Pred R Δ (fun x => F (r x) (v x))) :
    Pred R Γ (fun x => ∀ v, R.le v (R.len (a x)) → F x v) := by
  obtain ⟨u,fr,du⟩ := ha
  obtain ⟨v,hv,cv,dv⟩ := hf Γ.ext (Num.last R Γ)
  have fm := fr Γ.next (Nat.le_refl _)
  refine ⟨.ball Γ.next (.len u) v,by simp [Formula.bounded,Term.omits,fm,hv],
    by simp [Formula.rank,Term.sharp,cv],?_⟩
  intro σ x h
  rw [Ops.sat]
  apply forall_congr'
  intro w
  rw [Ops.eval,R.eval_set _ _ _ _ fm,du σ x h]
  exact forall_congr' (fun _ => dv _ _ (Ctx.assign h w))

theorem sharpEx (ha : Num R Γ a)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Pred R Δ (fun x => F (r x) (v x))) :
    Pred R Γ (fun x => ∃ v, R.le v (R.len (a x)) ∧ F x v) :=
  (ha.sharpAll (F := fun x v => ¬F x v) (fun {_ _} e {_} h => (hf e h).neg)).neg.congr
    (fun _ => by simp)

end FragDef.Num

namespace Sharp
variable {D : Type} {R : Ops D} {Γ : Ctx D}
theorem induct (H : R.Models 0) {σ : Val D} {x : Γ.X} {F : Γ.X → D → Prop}
    (hx : Γ.sat σ x) (hf : Pred R Γ.push (fun y => F y.1 y.2))
    (start : F x R.zero) (step : ∀ j, F x j → F x (R.succ j)) : ∀ j, F x j := by
  obtain ⟨a,ha,da⟩ := hf.test
  have eqv (v) := da _ _ (Ctx.assign hx v)
  exact fun j => (eqv j).mp (H.ind a ha Γ.next σ ((eqv _).mpr start)
    (fun v h => (eqv _).mpr (step v ((eqv _).mp h))) j)

def base (D : Type) : Ctx D := ⟨Unit,0,fun _ _ => True,fun h _ _ _ => h⟩

abbrev Def1 (R : Ops D) (F : D → Prop) :=
  ∀ {Γ : Ctx D} {a : Fn Γ},
    Num R Γ a →
    Pred R Γ (fun x => F (a x))

abbrev Def2 (R : Ops D) (F : D → D → Prop) :=
  ∀ {Γ : Ctx D} {a b : Fn Γ},
    Num R Γ a → Num R Γ b →
    Pred R Γ (fun x => F (a x) (b x))

abbrev Def3 (R : Ops D) (F : D → D → D → Prop) :=
  ∀ {Γ : Ctx D} {a b c : Fn Γ},
    Num R Γ a → Num R Γ b → Num R Γ c →
    Pred R Γ (fun x => F (a x) (b x) (c x))

abbrev Def4 (R : Ops D) (F : D → D → D → D → Prop) :=
  ∀ {Γ : Ctx D} {a b c d : Fn Γ},
    Num R Γ a → Num R Γ b → Num R Γ c → Num R Γ d →
    Pred R Γ (fun x => F (a x) (b x) (c x) (d x))

abbrev Def5 (R : Ops D) (F : D → D → D → D → D → Prop) :=
  ∀ {Γ : Ctx D} {a b c d e : Fn Γ},
    Num R Γ a → Num R Γ b → Num R Γ c → Num R Γ d → Num R Γ e →
    Pred R Γ (fun x => F (a x) (b x) (c x) (d x) (e x))

abbrev Def6 (R : Ops D) (F : D → D → D → D → D → D → Prop) :=
  ∀ {Γ : Ctx D} {a b c d e f : Fn Γ},
    Num R Γ a → Num R Γ b → Num R Γ c → Num R Γ d → Num R Γ e → Num R Γ f →
    Pred R Γ (fun x => F (a x) (b x) (c x) (d x) (e x) (f x))

abbrev Def7 (R : Ops D) (F : D → D → D → D → D → D → D → Prop) :=
  ∀ {Γ : Ctx D} {a b c d e f g : Fn Γ},
    Num R Γ a → Num R Γ b → Num R Γ c → Num R Γ d → Num R Γ e → Num R Γ f → Num R Γ g →
    Pred R Γ (fun x => F (a x) (b x) (c x) (d x) (e x) (f x) (g x))

abbrev Def8 (R : Ops D) (F : D → D → D → D → D → D → D → D → Prop) :=
  ∀ {Γ : Ctx D} {a b c d e f g h : Fn Γ},
    Num R Γ a → Num R Γ b → Num R Γ c → Num R Γ d → Num R Γ e → Num R Γ f → Num R Γ g → Num R Γ h →
    Pred R Γ (fun x => F (a x) (b x) (c x) (d x) (e x) (f x) (g x) (h x))

theorem induct0 (H : R.Models 0) {F : D → Prop}
    (hf : Def1 R F) 
    (start : F  R.zero) (step : ∀ j, F  j → F  (R.succ j)) :
    ∀ j, F  j := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  exact Sharp.induct H (Γ := Γ0) (F := fun x j => F  j) h0
    (hf (Num.last R Γ0)) start step

theorem induct1 (H : R.Models 0) {F : D → D → Prop}
    (hf : Def2 R F) (a : D)
    (start : F a R.zero) (step : ∀ j, F a j → F a (R.succ j)) :
    ∀ j, F a j := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ1 := Γ0.push
  have h1 := Ctx.assign h0 a
  exact Sharp.induct H (Γ := Γ1) (F := fun x j => F x.2 j) h1
    (hf ((Num.last R Γ0).lift Γ1.ext)
      (Num.last R Γ1)) start step

theorem induct2 (H : R.Models 0) {F : D → D → D → Prop}
    (hf : Def3 R F) (a b : D)
    (start : F a b R.zero) (step : ∀ j, F a b j → F a b (R.succ j)) :
    ∀ j, F a b j := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ1 := Γ0.push
  have h1 := Ctx.assign h0 a
  let Γ2 := Γ1.push
  have h2 := Ctx.assign h1 b
  exact Sharp.induct H (Γ := Γ2) (F := fun x j => F x.1.2 x.2 j) h2
    (hf (((Num.last R Γ0).lift Γ1.ext).lift Γ2.ext)
      ((Num.last R Γ1).lift Γ2.ext)
      (Num.last R Γ2)) start step

theorem induct3 (H : R.Models 0) {F : D → D → D → D → Prop}
    (hf : Def4 R F) (a b c : D)
    (start : F a b c R.zero) (step : ∀ j, F a b c j → F a b c (R.succ j)) :
    ∀ j, F a b c j := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ1 := Γ0.push
  have h1 := Ctx.assign h0 a
  let Γ2 := Γ1.push
  have h2 := Ctx.assign h1 b
  let Γ3 := Γ2.push
  have h3 := Ctx.assign h2 c
  exact Sharp.induct H (Γ := Γ3) (F := fun x j => F x.1.1.2 x.1.2 x.2 j) h3
    (hf ((((Num.last R Γ0).lift Γ1.ext).lift Γ2.ext).lift Γ3.ext)
      (((Num.last R Γ1).lift Γ2.ext).lift Γ3.ext)
      ((Num.last R Γ2).lift Γ3.ext)
      (Num.last R Γ3)) start step

theorem induct4 (H : R.Models 0) {F : D → D → D → D → D → Prop}
    (hf : Def5 R F) (a b c d : D)
    (start : F a b c d R.zero) (step : ∀ j, F a b c d j → F a b c d (R.succ j)) :
    ∀ j, F a b c d j := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ1 := Γ0.push
  have h1 := Ctx.assign h0 a
  let Γ2 := Γ1.push
  have h2 := Ctx.assign h1 b
  let Γ3 := Γ2.push
  have h3 := Ctx.assign h2 c
  let Γ4 := Γ3.push
  have h4 := Ctx.assign h3 d
  exact Sharp.induct H (Γ := Γ4) (F := fun x j => F x.1.1.1.2 x.1.1.2 x.1.2 x.2 j) h4
    (hf (((((Num.last R Γ0).lift Γ1.ext).lift Γ2.ext).lift Γ3.ext).lift Γ4.ext)
      ((((Num.last R Γ1).lift Γ2.ext).lift Γ3.ext).lift Γ4.ext)
      (((Num.last R Γ2).lift Γ3.ext).lift Γ4.ext)
      ((Num.last R Γ3).lift Γ4.ext)
      (Num.last R Γ4)) start step

theorem induct5 (H : R.Models 0) {F : D → D → D → D → D → D → Prop}
    (hf : Def6 R F) (a b c d e : D)
    (start : F a b c d e R.zero) (step : ∀ j, F a b c d e j → F a b c d e (R.succ j)) :
    ∀ j, F a b c d e j := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ1 := Γ0.push
  have h1 := Ctx.assign h0 a
  let Γ2 := Γ1.push
  have h2 := Ctx.assign h1 b
  let Γ3 := Γ2.push
  have h3 := Ctx.assign h2 c
  let Γ4 := Γ3.push
  have h4 := Ctx.assign h3 d
  let Γ5 := Γ4.push
  have h5 := Ctx.assign h4 e
  exact Sharp.induct H (Γ := Γ5) (F := fun x j => F x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2 j) h5
    (hf ((((((Num.last R Γ0).lift Γ1.ext).lift Γ2.ext).lift Γ3.ext).lift Γ4.ext).lift Γ5.ext)
      (((((Num.last R Γ1).lift Γ2.ext).lift Γ3.ext).lift Γ4.ext).lift Γ5.ext)
      ((((Num.last R Γ2).lift Γ3.ext).lift Γ4.ext).lift Γ5.ext)
      (((Num.last R Γ3).lift Γ4.ext).lift Γ5.ext)
      ((Num.last R Γ4).lift Γ5.ext)
      (Num.last R Γ5)) start step

theorem induct6 (H : R.Models 0) {F : D → D → D → D → D → D → D → Prop}
    (hf : Def7 R F) (a b c d e f : D)
    (start : F a b c d e f R.zero) (step : ∀ j, F a b c d e f j → F a b c d e f (R.succ j)) :
    ∀ j, F a b c d e f j := by
  let Γ0 := base D
  have h0 : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ1 := Γ0.push
  have h1 := Ctx.assign h0 a
  let Γ2 := Γ1.push
  have h2 := Ctx.assign h1 b
  let Γ3 := Γ2.push
  have h3 := Ctx.assign h2 c
  let Γ4 := Γ3.push
  have h4 := Ctx.assign h3 d
  let Γ5 := Γ4.push
  have h5 := Ctx.assign h4 e
  let Γ6 := Γ5.push
  have h6 := Ctx.assign h5 f
  exact Sharp.induct H (Γ := Γ6) (F := fun x j => F x.1.1.1.1.1.2 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2 j) h6
    (hf (((((((Num.last R Γ0).lift Γ1.ext).lift Γ2.ext).lift Γ3.ext).lift Γ4.ext).lift Γ5.ext).lift Γ6.ext)
      ((((((Num.last R Γ1).lift Γ2.ext).lift Γ3.ext).lift Γ4.ext).lift Γ5.ext).lift Γ6.ext)
      (((((Num.last R Γ2).lift Γ3.ext).lift Γ4.ext).lift Γ5.ext).lift Γ6.ext)
      ((((Num.last R Γ3).lift Γ4.ext).lift Γ5.ext).lift Γ6.ext)
      (((Num.last R Γ4).lift Γ5.ext).lift Γ6.ext)
      ((Num.last R Γ5).lift Γ6.ext)
      (Num.last R Γ6)) start step

end Sharp
end SIT
