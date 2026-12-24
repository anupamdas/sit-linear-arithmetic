import SIT.FragTableDef
import SIT.FragPosRows

namespace SIT.FragTable
open FragDef
noncomputable section
variable {m : Model} {T : Tree} {Γ : Ctx m.D}
  {p a t z : WFn m.h Γ} {n v : Fn Γ}

theorem Tree.Defined.reserve (ht : T.Defined m) (C : Nat) (ss : List Path)
    (hn : Num m.O Γ n) (hp : WNum m.h Γ p) (hv : Num m.O Γ v)
    {Q : Γ.X → m.R.Word → Prop}
    (inside : ∀ x b, Q x b → Inside (p x) b)
    (test : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {b : WFn m.h Δ}, WNum m.h Δ b → Both m.O Δ (fun x => Q (r x) (b x))) :
    Sig m.O Γ (fun x => T.reserve m (n x) (p x) C ss (Q x) (v x)) := by
  induction ss generalizing Γ with
  | nil =>
    have h := someInside hp (P := fun x b => m.M.le b.scale (p x).scale ∧ Q x b)
      (fun {_ _} e {_} hb => (hb.scale.le (hp.scale.lift e)).and (test e hb))
    refine (((Num.emb m.h Γ 1).le hv).yes.and h.no).congr ?_
    intro x
    rw [Tree.reserve]
    exact and_congr Iff.rfl ⟨fun k b l q => k ⟨b,inside x b q,l,q⟩,
      fun k ⟨b,_,l,q⟩ => k b l q⟩
  | cons s ss ih =>
    let K (x : Γ.X) (w : m.R.Word) (u : m.D) :=
      m.M.le (m.R.mulFn (power m w.scale (C+1)) u) (v x) ∧
      T.reserve m (n x) (p x) C ss (fun b => Q x b ∧ ¬ T.hits m (n x) w s b) u
    refine (hv.exWord m.h (Nat.le_refl _)
      (F := fun x w => ∃ u, m.O.le u (v x) ∧ K x w u) ?_).congr ?_
    · intro Δ r e w hw
      apply (hv.lift e).bind (F := fun x u => K (r x) (w x) u)
      intro Θ j g u hu
      have z := e.comp g
      have f := hw.lift g
      have h := (((f.scale.power m.h (C+1)).rmul m.h hu).le (hv.lift z)).yes
      refine h.and (ih (hn.lift z) (hp.lift z) hu
        (Q := fun x b => Q (r (j x)) b ∧ ¬ T.hits m (n (r (j x))) (w (j x)) s b)
        (fun _ _ h => inside _ _ h.1) ?_)
      intro Ξ i d b hb
      exact (test (z.comp d) hb).and
        (ht.hits (hn.lift (z.comp d)) (f.lift d) hb s).neg
    · intro x
      rw [Tree.reserve]
      constructor
      · rintro ⟨w,_,u,_,k⟩
        exact ⟨w,u,k⟩
      · rintro ⟨w,u,h,k⟩
        have hw := m.R.mul_le_mul (power_ge (word_one w) C) (Tree.reserve_one k)
        rw [m.R.mul_one] at hw
        have hu := m.R.mul_le_mul_right u (power_ge_one (word_one w) (C+1))
        rw [m.R.one_mul] at hu
        exact ⟨w,m.R.trans hw h,u,m.R.trans hu h,h,k⟩

theorem Tree.Defined.pending (ht : T.Defined m) (d : Nat)
    (hn : Num m.O Γ n) (hp : WNum m.h Γ p) (htab : WNum m.h Γ t) (ha : WNum m.h Γ a) :
    Both m.O Γ (fun x => pending T d m (n x) (p x) (t x) (a x)) :=
  (ht.marked hn hp ha (d+1)).and (htab.hasLookup ha (Nat.le_refl _)).neg

theorem Tree.Defined.credit (ht : T.Defined m) (d C : Nat)
    (hn : Num m.O Γ n) (hp : WNum m.h Γ p) (htab : WNum m.h Γ t) (hz : WNum m.h Γ z) :
    Sig m.O Γ (fun x => credit T d C m (n x) (p x) (t x) (z x)) := by
  refine (hn.bind (F := fun x v => m.M.le (m.R.mulFn (z x).scale v) (n x) ∧
    T.reserve m (n x) (p x) (C+2) (paths (d+1))
      (FragTable.pending T d m (n x) (p x) (t x)) v) ?_).congr ?_
  · intro Δ r e v hv
    refine ((((hz.scale.lift e).rmul m.h hv).le (hn.lift e)).yes).and
      (ht.reserve _ _ (hn.lift e) (hp.lift e) hv
        (Q := fun x => FragTable.pending T d m (n (r x)) (p (r x)) (t (r x)))
        (fun _ _ h => Tree.marked_inside h.1) ?_)
    intro Θ j g b hb
    have k := e.comp g
    exact ht.pending d (hn.lift k) (hp.lift k) (htab.lift k) hb
  · intro x
    constructor
    · rintro ⟨v,_,g⟩
      exact ⟨v,g⟩
    · rintro ⟨v,h,k⟩
      have hv := m.R.mul_le_mul_right v (word_one (z x))
      rw [m.R.one_mul] at hv
      exact ⟨v,m.R.trans hv h,h,k⟩

end
end SIT.FragTable
