import SIT.SharpDef

/-!
# Extremal search on a length interval

The parameters for the bound and moving index are placed above the
predicate's original slot. The old defining formula may still quantify
these slots internally, since its semantics is independent of that tail.
-/
namespace SIT.Sharp
open FragBuss Semantics FragDef

variable {D : Type} {R : Ops D} (H : R.Models 0)
    {Γ : Ctx D} {x : Γ.X} {σ : Val D} {F : Γ.X → D → Prop}
    {a d : D}

include H

private theorem window (hx : Γ.sat σ x) (hf : Pred R Γ.push (fun y => F y.1 y.2))
    (a d : D) (flip : Bool)
    {P : D → Prop} (eqv : ∀ t, P t ↔
      ∀ i, R.le i (R.len a) → R.le i d →
        (if flip then R.le t i else ¬ R.le t i) → ¬ F x i)
    (st : P R.zero) (step : ∀ j, P j → P (R.succ j)) : ∀ j, P j := by
  obtain ⟨f,b,c,s⟩ := hf
  let k := Γ.next
  let u : Formula := .le (.var (k+3)) (.var k)
  let v : Formula := if flip then u else .neg u
  let h : Formula := .ball k (.len (.var (k+1)))
    (.imp (.le (.var k) (.var (k+2))) (.imp v (.neg f)))
  let τ := set (set σ (k+1) a) (k+2) d
  have ht : Γ.sat τ x := Γ.stable (Γ.stable hx _ (Nat.le_succ _) _) _ (by omega) _
  have nat : h.test 0 = true := by
    cases flip <;> simp [h,v,u,Formula.test,Formula.rank,Formula.bounded,Term.sharp,Term.omits,
      b,c,FragRank.Ranks.atom,FragRank.Ranks.arrow,FragRank.Ranks.join,FragRank.Ranks.flip]
  have sat (t) : R.sat (set τ (k+3) t) h ↔ P t := by
    unfold h; rw [eqv,Ops.sat]
    apply forall_congr'
    intro i
    have e : R.sat (set (set τ (k+3) t) k i) f ↔ F x i :=
      s _ (x,i) (Ctx.assign (Γ.stable ht (k+3) (by omega) t) i)
    cases flip <;> simp only [Ops.eval,Ops.sat,v,u,e] <;>
      simp [Ops.sat,Ops.eval,τ,Semantics.set, show k ≠ k+1 by omega,show k+1 ≠ k by omega,
        show k+1 ≠ k+2 by omega,show k+1 ≠ k+3 by omega,
        show k+2 ≠ k by omega,show k+2 ≠ k+3 by omega,show k+3 ≠ k by omega]
  exact fun j => (sat j).mp (H.ind h nat _ τ ((sat _).mpr st)
    (fun i h => (sat _).mpr (step i ((sat _).mp h))) _)

theorem least (hx : Γ.sat σ x) (hf : Pred R Γ.push (fun y => F y.1 y.2))
    (hd : R.le d (R.len a)) (yes : F x d) :
    ∃ i, R.le i d ∧ F x i ∧ ∀ j, ¬ R.le i j → ¬ F x j := by
  apply Classical.byContradiction
  intro bad
  let P (t) := ∀ i, R.le i (R.len a) → R.le i d → ¬ R.le t i → ¬ F x i
  have all : ∀ t, P t := by
    refine window H (F := F) hx hf a d false (fun _ => Iff.rfl) ?_ ?_
    · exact fun i _ _ h => False.elim (h (H.discrete.least _))
    intro j ih i hi le lt f
    by_cases k : R.le j i
    · have e := H.discrete.antisymm k
        (Classical.byContradiction fun n => lt (H.discrete.discrete n))
      subst i
      exact bad ⟨j,le,f,fun y hy =>
        ih y (H.discrete.trans ((H.discrete.total j y).resolve_left hy) hi)
          (H.discrete.trans ((H.discrete.total j y).resolve_left hy) le) hy⟩
    · exact ih i hi le k f
  exact all (R.succ d) d hd (H.discrete.refl _) (H.discrete.succ_gt _) yes

theorem greatest (hx : Γ.sat σ x) (hf : Pred R Γ.push (fun y => F y.1 y.2))
    (bound : R.le d (R.len a)) (yes : ∃ i, R.le i d ∧ F x i) :
    ∃ i, R.le i d ∧ F x i ∧ ∀ j, R.le j d → ¬ R.le j i → ¬ F x j := by
  apply Classical.byContradiction
  intro bad
  let P (t) := ∀ i, R.le i (R.len a) → R.le i d → R.le t i → ¬ F x i
  -- Moving the lower endpoint while keeping a witness is a sharp assertion.
  obtain ⟨f,b,c,s⟩ := hf
  let k := Γ.next
  let h : Formula := .neg (.ball k (.len (.var (k+1)))
    (.imp (.le (.var k) (.var (k+2))) (.imp (.le (.var (k+3)) (.var k)) (.neg f))))
  let τ := set (set σ (k+1) a) (k+2) d
  have ht : Γ.sat τ x := Γ.stable (Γ.stable hx _ (Nat.le_succ _) _) _ (by omega) _
  have nat : h.test 0 = true := by
    simp [h,Formula.test,Formula.rank,Formula.bounded,Term.sharp,Term.omits,
      b,c,FragRank.Ranks.atom,FragRank.Ranks.arrow,FragRank.Ranks.join,FragRank.Ranks.flip]
  have sat (t) : R.sat (set τ (k+3) t) h ↔ ¬ P t := by
    unfold h; rw [Ops.sat,Ops.sat]
    apply not_congr
    apply forall_congr'
    intro i
    have e : R.sat (set (set τ (k+3) t) k i) f ↔ F x i :=
      s _ (x,i) (Ctx.assign (Γ.stable ht (k+3) (by omega) t) i)
    simp only [Ops.eval,Ops.sat,e]
    simp [τ,Semantics.set,show k+1 ≠ k by omega,
        show k+1 ≠ k+2 by omega,show k+1 ≠ k+3 by omega,
        show k+2 ≠ k by omega,show k+2 ≠ k+3 by omega,show k+3 ≠ k by omega]
  have all : ∀ t, ¬ P t := by
    intro j
    apply (sat _).mp
    apply H.ind h nat _ τ
    · obtain ⟨i,hi,p⟩ := yes
      exact (sat _).mpr (fun n => n _ (H.discrete.trans hi bound) hi (H.discrete.least _) p)
    intro i ih
    apply (sat _).mpr
    intro n
    apply (sat _).mp ih
    intro u l le ge p
    by_cases e : R.le u i
    · have eq := H.discrete.antisymm e ge
      subst u
      exact bad ⟨i,le,p,fun v hv gt => n v (H.discrete.trans hv bound) hv (H.discrete.discrete gt)⟩
    · exact n u l le (H.discrete.discrete e) p
  exact all (R.succ d) fun _ _ le ge => False.elim (H.discrete.succ_gt d (H.discrete.trans ge le))

end SIT.Sharp
