import SIT.SharpRec
import SIT.SharpLaw

/-!
# Additivity and singleton bounds for prefix counts

The induction assertions inspect the fixed readers. They quantify only
over endpoints and counts bounded by the length of the ambient parameter.
-/
namespace SIT.Sharp.PrefixLaw
open FragBuss FragDef Semantics

variable {D : Type} {R : Ops D} {Γ : Ctx D} {x : Γ.X} {σ : Val D}
    {A B C : Γ.X → D → D → Prop} {z m : Fn Γ}
    {P Q U : D → Prop} (H : R.Models 0)

private def SumAt (R : Ops D) (z : D) (A B C : D → D → Prop) (s : D) :=
  ∃ a, R.le a (R.len z) ∧ ∃ b, R.le b (R.len z) ∧ A s a ∧ B s b ∧ C s (R.add a b)

private theorem sumDef (hz : Num R Γ z) (da : RuleDef R Γ A) (db : RuleDef R Γ B)
    (dc : RuleDef R Γ C) {s : Fn Γ} (hs : Num R Γ s) :
    Pred R Γ (fun y => SumAt R (z y) (A y) (B y) (C y) (s y)) := by
  refine hz.sharpEx (F := fun y a => ∃ b, R.le b (R.len (z y)) ∧
      A y (s y) a ∧ B y (s y) b ∧ C y (s y) (R.add a b)) ?_
  intro Δ r e a ha
  refine (hz.lift e).sharpEx (F := fun y b =>
    A (r y) (s (r y)) (a y) ∧ B (r y) (s (r y)) b ∧
    C (r y) (s (r y)) (R.add (a y) b)) ?_
  intro Θ t f b hb
  have g := e.comp f
  exact (da g (hs.lift g) (ha.lift f)).and ((db g (hs.lift g) hb).and
    (dc g (hs.lift g) ((ha.lift f).add hb)))

private def AtMostOne (R : Ops D) (z : D) (C : D → D → Prop) (P : D → Prop) (s : D) :=
  C s R.zero ∨ (C s R.one ∧ ∃ i, R.le i (R.len z) ∧ ¬ R.le s i ∧ P i)

private theorem oneDef (hz : Num R Γ z) (dc : RuleDef R Γ C)
    {F : Γ.X → D → Prop} (dp : TestDef R Γ F) {s : Fn Γ} (hs : Num R Γ s) :
    Pred R Γ (fun y => AtMostOne R (z y) (C y) (F y) (s y)) := by
  let e : Ext Γ Γ id := ⟨Nat.le_refl _, fun h => h⟩
  refine (dc e hs (Num.zero R Γ)).or ((dc e hs (Num.one R Γ)).and ?_)
  refine hz.sharpEx (F := fun y i => ¬ R.le (s y) i ∧ F y i) ?_
  intro Δ r u i hi
  exact ((hs.lift u).leS hi).neg.and (dp u hi)

include H in
theorem sum (hx : Γ.sat σ x) (hz : Num R Γ z) (hm : Num R Γ m)
    (da : RuleDef R Γ A) (db : RuleDef R Γ B) (dc : RuleDef R Γ C)
    (small : R.le (m x) (R.len (z x)))
    (ha : PrefixLaw R (m x) P (A x)) (hb : PrefixLaw R (m x) Q (B x))
    (hc : PrefixLaw R (m x) U (C x)) (cover : ∀ j, ¬R.le (m x) j → (U j ↔ P j ∨ Q j))
    (disjoint : ∀ j, ¬R.le (m x) j → P j → ¬Q j)
    {s a b c : D} (hs : R.le s (m x)) (atA : A x s a) (atB : B x s b) (atC : C x s c) :
    c = R.add a b := by
  let d := H.discrete
  let I (y : Γ.X) (i : D) := R.le i (m y) → SumAt R (z y) (A y) (B y) (C y) i
  have all : ∀ i, I x i := by
    refine Sharp.induct H (F := I) hx ?_ ?_ ?_
    · exact ((Num.last R Γ).leS (hm.lift Γ.ext)).imp
        (sumDef (hz.lift Γ.ext) (da.lift Γ.ext) (db.lift Γ.ext) (dc.lift Γ.ext) (Num.last R Γ))
    · intro _
      refine ⟨_,d.least _,_,d.least _,ha.zero,hb.zero,?_⟩
      rw [d.add_zero]
      exact hc.zero
    · intro j ih le
      have lt : ¬R.le (m x) j := fun e => d.succ_gt j (d.trans le e)
      obtain ⟨u,_,v,_,hu,hv,hw⟩ := ih ((d.total _ _).resolve_right lt)
      obtain ⟨u',hu'⟩ := ha.total _ le
      obtain ⟨v',hv'⟩ := hb.total _ le
      obtain ⟨w',hw'⟩ := hc.total _ le
      refine ⟨u',d.trans (ha.bound le hu') (d.trans le small),
        v',d.trans (hb.bound le hv') (d.trans le small),hu',hv',?_⟩
      suffices w' = R.add u' v' by rwa [← this]
      have cw := hc.step lt hw hw'
      rcases ha.step lt hu hu' with ⟨p,eu⟩ | ⟨p,eu⟩
      · have ev := ((hb.step lt hv hv').resolve_left (fun z => disjoint j lt p z.1)).2
        have ew := (cw.resolve_right (fun z => z.1 ((cover j lt).mpr (.inl p)))).2
        rw [eu,ev,ew,Functional.Ops.succ,Functional.Ops.succ,d.add_assoc,d.add_comm v,d.add_assoc]
      · rcases hb.step lt hv hv' with ⟨q,ev⟩|⟨q,ev⟩
        · have ew := (cw.resolve_right (fun z => z.1 ((cover j lt).mpr (.inr q)))).2
          rw [eu,ev,ew,Functional.Ops.succ,Functional.Ops.succ,d.add_assoc]
        · have ew := (cw.resolve_left (fun z => q (((cover j lt).mp z.1).resolve_left p))).2
          rw [eu,ev,ew]
  obtain ⟨u,_,v,_,hu,hv,hw⟩ := all _ hs
  rw [ha.unique hs atA hu,hb.unique hs atB hv]
  exact hc.unique hs atC hw

include H in
theorem one {F : Γ.X → D → Prop} (hx : Γ.sat σ x) (hz : Num R Γ z) (hm : Num R Γ m)
    (dc : RuleDef R Γ C) (dp : TestDef R Γ F)
    (small : R.le (m x) (R.len (z x))) (hc : PrefixLaw R (m x) (F x) (C x))
    (inj : ∀ i j, ¬R.le (m x) i → ¬R.le (m x) j → F x i → F x j → i = j)
    {s c : D} (hs : R.le s (m x)) (atC : C x s c) :
    c = R.zero ∨ (c = R.one ∧ ∃ i, ¬R.le s i ∧ F x i) := by
  let d := H.discrete
  let I (y : Γ.X) (i : D) := R.le i (m y) → AtMostOne R (z y) (C y) (F y) i
  have all : ∀ i, I x i := by
    refine Sharp.induct H (F := I) hx ?_ ?_ ?_
    · refine ((Num.last R Γ).leS (hm.lift Γ.ext)).imp
        (oneDef (F := fun y => F y.1) (hz.lift Γ.ext) (dc.lift Γ.ext) ?_ (Num.last R Γ))
      exact fun {_ _} e {_} hi => dp (Γ.ext.comp e) hi
    · exact fun _ => Or.inl hc.zero
    · intro j ih le
      have lt : ¬R.le (m x) j := fun e => d.succ_gt j (d.trans le e)
      have lm := (d.total j (m x)).resolve_right lt
      obtain ⟨v,hv⟩ := hc.total _ le
      rcases ih lm with h|⟨h,i,li,l,p⟩
      · rcases hc.step lt h hv with ⟨q,e⟩|⟨_,e⟩
        · rw [e,d.succ_zero] at hv
          exact Or.inr ⟨hv,j,d.trans lm small,d.succ_gt j,q⟩
        · rw [e] at hv
          exact Or.inl hv
      · have n : ¬ F x j := fun q => l (by
          rw [inj i j (fun z => l (d.trans lm z)) lt p q]
          exact d.refl j)
        have e := ((hc.step lt h hv).resolve_left fun u => n u.1).2
        rw [e] at hv
        exact Or.inr ⟨hv,i,li,fun v => l (d.trans ((d.le_iff _ _).mpr ⟨R.one,rfl⟩) v),p⟩
  rcases all _ hs with h|⟨h,i,_,l,p⟩
  · exact .inl (hc.unique hs atC h)
  · exact .inr ⟨hc.unique hs atC h,i,l,p⟩

end SIT.Sharp.PrefixLaw
