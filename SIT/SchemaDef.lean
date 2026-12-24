import SIT.Schema
import SIT.GrammarDef

/-!
# Representing the arithmetic axiom test

The binding lemmas combine a bounded quantifier with the corresponding
grammar test. Each numerical constructor is lifted through the context
extensions at which its arguments become available.
-/

namespace SIT.Rep
open Schema

variable {Γ : Ctx} {n : Γ.X → Nat}

theorem Pred.someName (hn : Num Γ n) {p : Γ.X → Nat → Prop}
    (hp : ∀ {Δ : Ctx} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {a : Δ.X → Nat}, Num Δ a → Pred Δ (fun x => p (r x) (a x))) :
    Pred Γ (fun x => Schema.someName (n x) (p x)) := by
  refine Pred.bex hn (p := fun x a => StringArithmetic.IsVar a ∧ p x a) ?_
  intro Δ r e a ha
  exact Pred.and ha.isVar (hp e ha)

theorem Pred.someForm (hn : Num Γ n) {p : Γ.X → Nat → Prop}
    (hp : ∀ {Δ : Ctx} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {a : Δ.X → Nat}, Num Δ a → Pred Δ (fun x => p (r x) (a x))) :
    Pred Γ (fun x => Schema.someForm (n x) (p x)) := by
  refine Pred.bex hn (p := fun x a => Grammar.FormCode a ∧ p x a) ?_
  intro Δ r e a ha
  exact Pred.and ha.formCode (hp e ha)

theorem Pred.someMatrix (hn : Num Γ n) {p : Γ.X → Nat → Prop}
    (hp : ∀ {Δ : Ctx} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {a : Δ.X → Nat}, Num Δ a → Pred Δ (fun x => p (r x) (a x))) :
    Pred Γ (fun x => Schema.someMatrix (n x) (p x)) := by
  refine Pred.bex hn (p := fun x a => Grammar.MatrixCode a ∧ p x a) ?_
  intro Δ r e a ha
  exact Pred.and ha.matrixCode (hp e ha)

private theorem finiteList (hn : Num Γ n) (as : List Fm) :
    Pred Γ (fun x => as.any (fun a => Words.code a == n x) = true) := by
  induction as with
  | nil =>
    exact (hn.ne hn).congr (by simp)
  | cons a as ih =>
    exact (Pred.or ((Num.const Γ (Words.code a)).eq hn) ih).congr (by simp)


private theorem existential {x a : Γ.X → Nat} (hx : Num Γ x) (ha : Num Γ a) :
    Num Γ (fun u => exC (x u) (a u)) :=
  (hx.binary (ha.unary 9) 11).unary 9

private theorem inductionCode {a : Γ.X → Nat} (ha : Num Γ a) :
    Num Γ (fun u => indC (a u)) := by
  have h₀ := Num.const Γ 17
  have h₁ := Num.const Γ 272
  have init := h₀.binary ((h₀.unary 3).binary ha 8) 11
  have old := h₀.binary ((h₀.binary h₁ 2).binary ha 8) 11
  have next := h₀.binary ((h₁.binary h₀ 4).binary ha 8) 11
  have step := h₁.binary (old.binary next 8) 11
  exact ((init.binary (step.unary 9) 8).unary 9).binary (h₀.binary ha 11) 8

private theorem schema_k (hn : Num Γ n) : Pred Γ (fun x => kCase (n x)) := by
  unfold kCase
  apply Pred.someForm hn
  intro Δ1 f1 e1 A hA
  apply Pred.someForm (hn.lift e1)
  intro Δ2 f2 e2 B hB
  have uA := (hA.lift e2)
  exact (uA.binary (hB.binary uA 8) 8).eq (hn.lift (e1.comp e2))

private theorem schema_s (hn : Num Γ n) : Pred Γ (fun x => sCase (n x)) := by
  unfold sCase
  apply Pred.someForm hn
  intro Δ1 f1 e1 A hA
  apply Pred.someForm (hn.lift e1)
  intro Δ2 f2 e2 B hB
  apply Pred.someForm (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 C hC
  have uA := (hA.lift (e2.comp e3))
  have uB := (hB.lift e3)
  exact ((uA.binary (uB.binary hC 8) 8).binary ((uA.binary uB 8).binary (uA.binary hC 8) 8) 8).eq (hn.lift ((e1.comp e2).comp e3))

private theorem schema_cl (hn : Num Γ n) : Pred Γ (fun x => clCase (n x)) := by
  unfold clCase
  apply Pred.someForm hn
  intro Δ1 f1 e1 A hA
  apply Pred.someForm (hn.lift e1)
  intro Δ2 f2 e2 B hB
  have uA := (hA.lift e2)
  exact (((uA.unary 9).binary (hB.unary 9) 8).binary (hB.binary uA 8) 8).eq (hn.lift (e1.comp e2))

private theorem schema_iL (hn : Num Γ n) : Pred Γ (fun x => iLCase (n x)) := by
  unfold iLCase
  apply Pred.someForm hn
  intro Δ1 f1 e1 A hA
  apply Pred.someForm (hn.lift e1)
  intro Δ2 f2 e2 B hB
  have uA := (hA.lift e2)
  exact ((uA.binary hB 10).binary (uA.binary hB 8) 8).eq (hn.lift (e1.comp e2))

private theorem schema_iR (hn : Num Γ n) : Pred Γ (fun x => iRCase (n x)) := by
  unfold iRCase
  apply Pred.someForm hn
  intro Δ1 f1 e1 A hA
  apply Pred.someForm (hn.lift e1)
  intro Δ2 f2 e2 B hB
  have uA := (hA.lift e2)
  exact ((uA.binary hB 10).binary (hB.binary uA 8) 8).eq (hn.lift (e1.comp e2))

private theorem schema_iI (hn : Num Γ n) : Pred Γ (fun x => iICase (n x)) := by
  unfold iICase
  apply Pred.someForm hn
  intro Δ1 f1 e1 A hA
  apply Pred.someForm (hn.lift e1)
  intro Δ2 f2 e2 B hB
  have uA := (hA.lift e2)
  exact ((uA.binary hB 8).binary ((hB.binary uA 8).binary (uA.binary hB 10) 8) 8).eq (hn.lift (e1.comp e2))

private theorem schema_dist (hn : Num Γ n) : Pred Γ (fun x => distCase (n x)) := by
  unfold distCase
  apply Pred.someName hn
  intro Δ1 f1 e1 x hx
  apply Pred.someForm (hn.lift e1)
  intro Δ2 f2 e2 A hA
  apply Pred.someForm (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 B hB
  have ux := (hx.lift (e2.comp e3))
  have uA := (hA.lift e3)
  exact ((ux.binary (uA.binary hB 8) 11).binary ((ux.binary uA 11).binary (ux.binary hB 11) 8) 8).eq (hn.lift ((e1.comp e2).comp e3))

private theorem schema_t (hn : Num Γ n) : Pred Γ (fun x => tCase (n x)) := by
  unfold tCase
  apply Pred.someName hn
  intro Δ1 f1 e1 x hx
  apply Pred.someForm (hn.lift e1)
  intro Δ2 f2 e2 A hA
  have ux := (hx.lift e2)
  exact ((ux.binary hA 11).binary hA 8).eq (hn.lift (e1.comp e2))

private theorem schema_four (hn : Num Γ n) : Pred Γ (fun x => fourCase (n x)) := by
  unfold fourCase
  apply Pred.someName hn
  intro Δ1 f1 e1 x hx
  apply Pred.someForm (hn.lift e1)
  intro Δ2 f2 e2 A hA
  have ux := (hx.lift e2)
  exact ((ux.binary hA 11).binary (ux.binary (ux.binary hA 11) 11) 8).eq (hn.lift (e1.comp e2))

private theorem schema_comm (hn : Num Γ n) : Pred Γ (fun x => commCase (n x)) := by
  unfold commCase
  apply Pred.someName hn
  intro Δ1 f1 e1 x hx
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 y hy
  apply Pred.someForm (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 A hA
  have ux := (hx.lift (e2.comp e3))
  have uy := (hy.lift e3)
  exact ((ux.binary (uy.binary hA 11) 11).binary (uy.binary (ux.binary hA 11) 11) 8).eq (hn.lift ((e1.comp e2).comp e3))

private theorem schema_five (hn : Num Γ n) : Pred Γ (fun x => fiveCase (n x)) := by
  unfold fiveCase
  apply Pred.someName hn
  intro Δ1 f1 e1 x hx
  apply Pred.someForm (hn.lift e1)
  intro Δ2 f2 e2 A hA
  have ux := (hx.lift e2)
  exact (((ux.binary hA 11).unary 9).binary (ux.binary ((ux.binary hA 11).unary 9) 11) 8).eq (hn.lift (e1.comp e2))

private theorem schema_eqRefl (hn : Num Γ n) : Pred Γ (fun x => eqReflCase (n x)) := by
  unfold eqReflCase
  apply Pred.someName hn
  intro Δ1 f1 e1 x hx
  exact (hx.binary hx 2).eq (hn.lift e1)

private theorem schema_eqSymm (hn : Num Γ n) : Pred Γ (fun x => eqSymmCase (n x)) := by
  unfold eqSymmCase
  apply Pred.someName hn
  intro Δ1 f1 e1 x hx
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 y hy
  have ux := (hx.lift e2)
  exact ((ux.binary hy 2).binary (hy.binary ux 2) 8).eq (hn.lift (e1.comp e2))

private theorem schema_eqTrans (hn : Num Γ n) : Pred Γ (fun x => eqTransCase (n x)) := by
  unfold eqTransCase
  apply Pred.someName hn
  intro Δ1 f1 e1 x hx
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 y hy
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 z hz
  have ux := (hx.lift (e2.comp e3))
  have uy := (hy.lift e3)
  exact ((ux.binary uy 2).binary ((uy.binary hz 2).binary (ux.binary hz 2) 8) 8).eq (hn.lift ((e1.comp e2).comp e3))

private theorem schema_den (hn : Num Γ n) : Pred Γ (fun x => denCase (n x)) := by
  unfold denCase
  apply Pred.someName hn
  intro Δ1 f1 e1 x hx
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 y hy
  have ux := (hx.lift e2)
  exact Pred.and (ux.ne hy)
    ((existential ux (ux.binary hy 2)).eq (hn.lift (e1.comp e2)))

private theorem schema_ax12 (hn : Num Γ n) : Pred Γ (fun x => ax12Case (n x)) := by
  unfold ax12Case
  apply Pred.someName hn
  intro Δ1 f1 e1 x hx
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 y hy
  apply Pred.someForm (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 A hA
  have ux := (hx.lift (e2.comp e3))
  have uy := (hy.lift e3)
  exact ((ux.binary uy 2).binary ((uy.binary hA 11).binary (ux.binary ((ux.binary uy 2).binary hA 8) 11) 8) 8).eq (hn.lift ((e1.comp e2).comp e3))

private theorem schema_bd (hn : Num Γ n) : Pred Γ (fun x => bdCase (n x)) := by
  unfold bdCase
  apply Pred.someName hn
  intro Δ1 f1 e1 x hx
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 y hy
  apply Pred.someForm (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 A hA
  have ux := (hx.lift (e2.comp e3))
  have uy := (hy.lift e3)
  exact Pred.and (ux.ne uy)
    (((ux.ternary uy hA 12).binary (ux.binary ((ux.binary uy 7).binary hA 8) 11) 10).eq (hn.lift ((e1.comp e2).comp e3)))

private theorem schema_ind (hn : Num Γ n) : Pred Γ (fun x => indCase (n x)) := by
  unfold indCase
  apply Pred.someMatrix hn
  intro Δ1 f1 e1 A hA
  exact (inductionCode hA).eq (hn.lift e1)

private theorem schema_congr_zero (hn : Num Γ n) : Pred Γ (fun x => congr_zeroCase (n x)) := by
  unfold congr_zeroCase
  apply Pred.someName hn
  intro Δ1 f1 e1 x hx
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 y hy
  have ux := (hx.lift e2)
  exact ((ux.binary hy 2).binary ((ux.unary 3).binary (hy.unary 3) 8) 8).eq (hn.lift (e1.comp e2))

private theorem schema_congr_succL (hn : Num Γ n) : Pred Γ (fun x => congr_succLCase (n x)) := by
  unfold congr_succLCase
  apply Pred.someName hn
  intro Δ1 f1 e1 z hz
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 x hx
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 y hy
  have uz := (hz.lift (e2.comp e3))
  have ux := (hx.lift e3)
  exact ((ux.binary hy 2).binary ((ux.binary uz 4).binary (hy.binary uz 4) 8) 8).eq (hn.lift ((e1.comp e2).comp e3))

private theorem schema_congr_succR (hn : Num Γ n) : Pred Γ (fun x => congr_succRCase (n x)) := by
  unfold congr_succRCase
  apply Pred.someName hn
  intro Δ1 f1 e1 z hz
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 x hx
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 y hy
  have uz := (hz.lift (e2.comp e3))
  have ux := (hx.lift e3)
  exact ((ux.binary hy 2).binary ((uz.binary ux 4).binary (uz.binary hy 4) 8) 8).eq (hn.lift ((e1.comp e2).comp e3))

private theorem schema_congr_leL (hn : Num Γ n) : Pred Γ (fun x => congr_leLCase (n x)) := by
  unfold congr_leLCase
  apply Pred.someName hn
  intro Δ1 f1 e1 z hz
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 x hx
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 y hy
  have uz := (hz.lift (e2.comp e3))
  have ux := (hx.lift e3)
  exact ((ux.binary hy 2).binary ((ux.binary uz 7).binary (hy.binary uz 7) 8) 8).eq (hn.lift ((e1.comp e2).comp e3))

private theorem schema_congr_leR (hn : Num Γ n) : Pred Γ (fun x => congr_leRCase (n x)) := by
  unfold congr_leRCase
  apply Pred.someName hn
  intro Δ1 f1 e1 z hz
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 x hx
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 y hy
  have uz := (hz.lift (e2.comp e3))
  have ux := (hx.lift e3)
  exact ((ux.binary hy 2).binary ((uz.binary ux 7).binary (uz.binary hy 7) 8) 8).eq (hn.lift ((e1.comp e2).comp e3))

private theorem schema_congr_addL (hn : Num Γ n) : Pred Γ (fun x => congr_addLCase (n x)) := by
  unfold congr_addLCase
  apply Pred.someName hn
  intro Δ1 f1 e1 z hz
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 t ht
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 x hx
  apply Pred.someName (hn.lift ((e1.comp e2).comp e3))
  intro Δ4 f4 e4 y hy
  have uz := (hz.lift ((e2.comp e3).comp e4))
  have ut := (ht.lift (e3.comp e4))
  have ux := (hx.lift e4)
  exact ((ux.binary hy 2).binary ((ux.ternary uz ut 5).binary (hy.ternary uz ut 5) 8) 8).eq (hn.lift (((e1.comp e2).comp e3).comp e4))

private theorem schema_congr_addM (hn : Num Γ n) : Pred Γ (fun x => congr_addMCase (n x)) := by
  unfold congr_addMCase
  apply Pred.someName hn
  intro Δ1 f1 e1 z hz
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 t ht
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 x hx
  apply Pred.someName (hn.lift ((e1.comp e2).comp e3))
  intro Δ4 f4 e4 y hy
  have uz := (hz.lift ((e2.comp e3).comp e4))
  have ut := (ht.lift (e3.comp e4))
  have ux := (hx.lift e4)
  exact ((ux.binary hy 2).binary ((uz.ternary ux ut 5).binary (uz.ternary hy ut 5) 8) 8).eq (hn.lift (((e1.comp e2).comp e3).comp e4))

private theorem schema_congr_addR (hn : Num Γ n) : Pred Γ (fun x => congr_addRCase (n x)) := by
  unfold congr_addRCase
  apply Pred.someName hn
  intro Δ1 f1 e1 z hz
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 t ht
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 x hx
  apply Pred.someName (hn.lift ((e1.comp e2).comp e3))
  intro Δ4 f4 e4 y hy
  have uz := (hz.lift ((e2.comp e3).comp e4))
  have ut := (ht.lift (e3.comp e4))
  have ux := (hx.lift e4)
  exact ((ux.binary hy 2).binary ((uz.ternary ut ux 5).binary (uz.ternary ut hy 5) 8) 8).eq (hn.lift (((e1.comp e2).comp e3).comp e4))

private theorem schema_congr_mulL (hn : Num Γ n) : Pred Γ (fun x => congr_mulLCase (n x)) := by
  unfold congr_mulLCase
  apply Pred.someName hn
  intro Δ1 f1 e1 z hz
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 t ht
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 x hx
  apply Pred.someName (hn.lift ((e1.comp e2).comp e3))
  intro Δ4 f4 e4 y hy
  have uz := (hz.lift ((e2.comp e3).comp e4))
  have ut := (ht.lift (e3.comp e4))
  have ux := (hx.lift e4)
  exact ((ux.binary hy 2).binary ((ux.ternary uz ut 6).binary (hy.ternary uz ut 6) 8) 8).eq (hn.lift (((e1.comp e2).comp e3).comp e4))

private theorem schema_congr_mulM (hn : Num Γ n) : Pred Γ (fun x => congr_mulMCase (n x)) := by
  unfold congr_mulMCase
  apply Pred.someName hn
  intro Δ1 f1 e1 z hz
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 t ht
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 x hx
  apply Pred.someName (hn.lift ((e1.comp e2).comp e3))
  intro Δ4 f4 e4 y hy
  have uz := (hz.lift ((e2.comp e3).comp e4))
  have ut := (ht.lift (e3.comp e4))
  have ux := (hx.lift e4)
  exact ((ux.binary hy 2).binary ((uz.ternary ux ut 6).binary (uz.ternary hy ut 6) 8) 8).eq (hn.lift (((e1.comp e2).comp e3).comp e4))

private theorem schema_congr_mulR (hn : Num Γ n) : Pred Γ (fun x => congr_mulRCase (n x)) := by
  unfold congr_mulRCase
  apply Pred.someName hn
  intro Δ1 f1 e1 z hz
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 t ht
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 x hx
  apply Pred.someName (hn.lift ((e1.comp e2).comp e3))
  intro Δ4 f4 e4 y hy
  have uz := (hz.lift ((e2.comp e3).comp e4))
  have ut := (ht.lift (e3.comp e4))
  have ux := (hx.lift e4)
  exact ((ux.binary hy 2).binary ((uz.ternary ut ux 6).binary (uz.ternary ut hy 6) 8) 8).eq (hn.lift (((e1.comp e2).comp e3).comp e4))

private theorem schema_vac_eq (hn : Num Γ n) : Pred Γ (fun x => vac_eqCase (n x)) := by
  unfold vac_eqCase
  apply Pred.someName hn
  intro Δ1 f1 e1 y hy
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 z hz
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 x hx
  have uy := (hy.lift (e2.comp e3))
  have uz := (hz.lift e3)
  exact Pred.and (Pred.and (hx.ne uy) (hx.ne uz))
    (((uy.binary uz 2).binary (hx.binary (uy.binary uz 2) 11) 8).eq (hn.lift ((e1.comp e2).comp e3)))

private theorem schema_vac_zero (hn : Num Γ n) : Pred Γ (fun x => vac_zeroCase (n x)) := by
  unfold vac_zeroCase
  apply Pred.someName hn
  intro Δ1 f1 e1 y hy
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 x hx
  have uy := (hy.lift e2)
  exact Pred.and (hx.ne uy)
    (((uy.unary 3).binary (hx.binary (uy.unary 3) 11) 8).eq (hn.lift (e1.comp e2)))

private theorem schema_vac_succ (hn : Num Γ n) : Pred Γ (fun x => vac_succCase (n x)) := by
  unfold vac_succCase
  apply Pred.someName hn
  intro Δ1 f1 e1 y hy
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 z hz
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 x hx
  have uy := (hy.lift (e2.comp e3))
  have uz := (hz.lift e3)
  exact Pred.and (Pred.and (hx.ne uy) (hx.ne uz))
    (((uy.binary uz 4).binary (hx.binary (uy.binary uz 4) 11) 8).eq (hn.lift ((e1.comp e2).comp e3)))

private theorem schema_vac_add (hn : Num Γ n) : Pred Γ (fun x => vac_addCase (n x)) := by
  unfold vac_addCase
  apply Pred.someName hn
  intro Δ1 f1 e1 y hy
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 z hz
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 t ht
  apply Pred.someName (hn.lift ((e1.comp e2).comp e3))
  intro Δ4 f4 e4 x hx
  have uy := (hy.lift ((e2.comp e3).comp e4))
  have uz := (hz.lift (e3.comp e4))
  have ut := (ht.lift e4)
  exact Pred.and (Pred.and (hx.ne uy) (Pred.and (hx.ne uz) (hx.ne ut)))
    (((uy.ternary uz ut 5).binary (hx.binary (uy.ternary uz ut 5) 11) 8).eq (hn.lift (((e1.comp e2).comp e3).comp e4)))

private theorem schema_vac_mul (hn : Num Γ n) : Pred Γ (fun x => vac_mulCase (n x)) := by
  unfold vac_mulCase
  apply Pred.someName hn
  intro Δ1 f1 e1 y hy
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 z hz
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 t ht
  apply Pred.someName (hn.lift ((e1.comp e2).comp e3))
  intro Δ4 f4 e4 x hx
  have uy := (hy.lift ((e2.comp e3).comp e4))
  have uz := (hz.lift (e3.comp e4))
  have ut := (ht.lift e4)
  exact Pred.and (Pred.and (hx.ne uy) (Pred.and (hx.ne uz) (hx.ne ut)))
    (((uy.ternary uz ut 6).binary (hx.binary (uy.ternary uz ut 6) 11) 8).eq (hn.lift (((e1.comp e2).comp e3).comp e4)))

private theorem schema_vac_le (hn : Num Γ n) : Pred Γ (fun x => vac_leCase (n x)) := by
  unfold vac_leCase
  apply Pred.someName hn
  intro Δ1 f1 e1 y hy
  apply Pred.someName (hn.lift e1)
  intro Δ2 f2 e2 z hz
  apply Pred.someName (hn.lift (e1.comp e2))
  intro Δ3 f3 e3 x hx
  have uy := (hy.lift (e2.comp e3))
  have uz := (hz.lift e3)
  exact Pred.and (Pred.and (hx.ne uy) (hx.ne uz))
    (((uy.binary uz 7).binary (hx.binary (uy.binary uz 7) 11) 8).eq (hn.lift ((e1.comp e2).comp e3)))

private theorem group_propositional (hn : Num Γ n) : Pred Γ (fun x => propositional (n x)) :=
  Pred.or (schema_k hn)
    (Pred.or (schema_s hn)
    (Pred.or (schema_cl hn)
    (Pred.or (schema_iL hn)
    (Pred.or (schema_iR hn)
    ((schema_iI hn))))))

private theorem group_quantifier (hn : Num Γ n) : Pred Γ (fun x => quantifier (n x)) :=
  Pred.or (schema_dist hn)
    (Pred.or (schema_t hn)
    (Pred.or (schema_four hn)
    (Pred.or (schema_comm hn)
    ((schema_five hn)))))

private theorem group_other (hn : Num Γ n) : Pred Γ (fun x => other (n x)) :=
  Pred.or (schema_eqRefl hn)
    (Pred.or (schema_eqSymm hn)
    (Pred.or (schema_eqTrans hn)
    (Pred.or (schema_den hn)
    (Pred.or (schema_ax12 hn)
    (Pred.or (schema_bd hn)
    ((schema_ind hn)))))))

private theorem group_congruence (hn : Num Γ n) : Pred Γ (fun x => congruence (n x)) :=
  Pred.or (schema_congr_zero hn)
    (Pred.or (schema_congr_succL hn)
    (Pred.or (schema_congr_succR hn)
    (Pred.or (schema_congr_leL hn)
    (Pred.or (schema_congr_leR hn)
    (Pred.or (schema_congr_addL hn)
    (Pred.or (schema_congr_addM hn)
    (Pred.or (schema_congr_addR hn)
    (Pred.or (schema_congr_mulL hn)
    (Pred.or (schema_congr_mulM hn)
    ((schema_congr_mulR hn)))))))))))

private theorem group_vacuity (hn : Num Γ n) : Pred Γ (fun x => vacuity (n x)) :=
  Pred.or (schema_vac_eq hn)
    (Pred.or (schema_vac_zero hn)
    (Pred.or (schema_vac_succ hn)
    (Pred.or (schema_vac_add hn)
    (Pred.or (schema_vac_mul hn)
    ((schema_vac_le hn))))))

/-- The exact numerical test for arithmetic axioms has a single
    representation, uniformly for every represented input function. -/
theorem Num.axCode (hn : Num Γ n) : Pred Γ (fun x => Schema.AxCode (n x)) := by
  refine Pred.congr (p := fun x => unroll (n x)) ?_ (fun _ => (unroll_iff _).symm)
  exact Pred.or (group_propositional hn)
    (Pred.or (group_quantifier hn)
      (Pred.or (group_other hn)
        (Pred.or (group_congruence hn)
          (Pred.or (group_vacuity hn) (finiteList hn Arithmetic.base)))))

end SIT.Rep
