import SIT.SharpRec

/-!
# Fixed width fields with chronological access

The j-th nonzero row is placed at low-end field index t-j. This makes
all earlier rows available to a causal bit prescription. Row zero is
always available at value zero and takes no space.
-/

namespace SIT.Sharp
open FragBuss FragDef
variable {D : Type} {R : Ops D} {Γ : Ctx D}
  {w v t z j k i ℓ c d p b : D}

/-- Read a block of ℓ bits of w, at low-end field index k. -/
def Packed (R : Ops D) (w ℓ k c : D) : Prop :=
  R.le (R.len c) ℓ ∧
    ∀ i, R.le i ℓ → ¬ R.le ℓ i → (Bit R w (R.add (R.mul k ℓ) i) ↔ Bit R c i)

/-- A row contains at most |z| and occupies ||z|| bits. -/
def Row (R : Ops D) (z t w j c : D) : Prop :=
  (j = R.zero ∧ c = R.zero) ∨ (j ≠ R.zero ∧ R.le c (R.len z) ∧
    ∃ k, R.le k (R.len z) ∧ R.add j k = t ∧ Packed R w (R.len (R.len z)) k c)

theorem Packed.definable {w a k c : Fn Γ} (hw : Num R Γ w) (ha : Num R Γ a)
    (hk : Num R Γ k) (hc : Num R Γ c) :
    Pred R Γ (fun x => Packed R (w x) (R.len (a x)) (k x) (c x)) := by
  refine (hc.len.leS ha.len).and (ha.sharpAll (F := fun x i =>
    ¬ R.le (R.len (a x)) i → (Bit R (w x) (R.add (R.mul (k x) (R.len (a x))) i)
      ↔ Bit R (c x) i)) ?_)
  intro Δ s e i hi
  exact ((ha.len.lift e).leS hi).neg.imp
    ((Bit.definable (hw.lift e) (((hk.mul ha.len).lift e).add hi)).iff
      (Bit.definable (hc.lift e) hi))

theorem Row.definable {z t w j c : Fn Γ} (hz : Num R Γ z) (ht : Num R Γ t)
    (hw : Num R Γ w) (hj : Num R Γ j) (hc : Num R Γ c) :
    Pred R Γ (fun x => Row R (z x) (t x) (w x) (j x) (c x)) := by
  have zero := hj.eqS (Num.zero R Γ)
  refine (zero.and (hc.eqS (Num.zero R Γ))).or (zero.neg.and
    ((hc.leS hz.len).and (hz.sharpEx (F := fun x k => R.add (j x) k = t x ∧
      Packed R (w x) (R.len (R.len (z x))) k (c x)) ?_)))
  intro Δ s e k hk
  exact (((hj.lift e).add hk).eqS (ht.lift e)).and
    (Packed.definable (hw.lift e) (hz.len.lift e) hk (hc.lift e))

theorem Row.zero (R : Ops D) (z t w : D) : Row R z t w R.zero R.zero :=
  Or.inl ⟨rfl,rfl⟩

section
variable (H : R.Models 0)
include H

theorem Packed.read (h : Packed R w ℓ k c) (hi : ¬ R.le ℓ i) :
    Bit R w (R.add (R.mul k ℓ) i) ↔ Bit R c i :=
  h.2 i ((H.discrete.total _ _).resolve_right hi) hi

theorem Packed.unique (h : Packed R w ℓ k c) (g : Packed R w ℓ k d) : c = d :=
  bit_ext H h.1 g.1 (fun _ hi => (h.read H hi).symm.trans (g.read H hi))

private theorem cancelL (h : R.add b i = R.add b j) : i = j := by
  rw [H.discrete.add_comm b i, H.discrete.add_comm b j] at h
  exact H.discrete.add_cancel h

theorem Row.bound (h : Row R z t w j c) : R.le c (R.len z) := by
  rcases h with ⟨_,rfl⟩ | ⟨_,hc,_⟩
  · exact H.discrete.least _
  · exact hc

theorem Row.unique (h : Row R z t w j c) (g : Row R z t w j d) : c = d := by
  rcases h with ⟨ej,ec⟩ | ⟨ne,_,k,_,hk,h⟩ <;>
    rcases g with ⟨ej',ed⟩ | ⟨ne',_,p,_,hp,g⟩
  · exact ec.trans ed.symm
  · exact absurd ej ne'
  · exact absurd ej' ne
  · cases cancelL H (hk.trans hp.symm)
    exact h.unique H g

theorem Packed.mul_succ (k ℓ : D) :
    R.mul (R.succ k) ℓ = R.add (R.mul k ℓ) ℓ := by
  let h := H.discrete
  unfold Functional.Ops.succ
  rw [h.mul_comm, h.mul_add, h.mul_one, h.mul_comm ℓ]

theorem Packed.before (hi : ¬ R.le ℓ i) (hk : ¬ R.le p k) :
    ¬ R.le (R.mul p ℓ) (R.add (R.mul k ℓ) i) := by
  let h := H.discrete
  intro ge
  have he := h.trans (h.mul_mono ℓ (h.discrete hk)) ge
  rw [Packed.mul_succ H, h.add_comm (R.mul k ℓ) ℓ, h.add_comm (R.mul k ℓ) i] at he
  exact hi ((h.add_le _ _ _).mpr he)

theorem Packed.before_bit (hi : ¬ R.le ℓ i) (hk : ¬ R.le p k) :
    ¬ R.le (R.add (R.mul p ℓ) b) (R.add (R.mul k ℓ) i) :=
  fun ge => Packed.before H hi hk (H.discrete.trans
    ((H.discrete.le_iff _ _).mpr ⟨b,rfl⟩) ge)

theorem Packed.address (hi : ¬ R.le ℓ i) (hb : ¬ R.le ℓ b)
    (e : R.add (R.mul k ℓ) i = R.add (R.mul p ℓ) b) :
    k = p ∧ i = b := by
  let h := H.discrete
  have kp : k = p := h.antisymm
    (Classical.byContradiction fun ne => Packed.before_bit H hb ne
      (e ▸ h.refl _ : R.le (R.add (R.mul k ℓ) i) (R.add (R.mul p ℓ) b)))
    (Classical.byContradiction fun ne => Packed.before_bit H hi ne
      (e ▸ h.refl _ : R.le (R.add (R.mul p ℓ) b) (R.add (R.mul k ℓ) i)))
  cases kp
  exact ⟨rfl,cancelL H e⟩

theorem Row.slot_lt (ne : j ≠ R.zero) (e : R.add j k = t) : ¬ R.le t k := by
  let h := H.discrete
  have l := (h.add_le R.one j k).mp (h.one_le ne)
  rw [e, h.add_comm] at l
  exact fun g => h.succ_gt k (h.trans l g)

/-- A read of an earlier row is unaffected by changing bits at or below
the current position of the next row, or beyond the tape length. -/
theorem Row.transfer (eq : R.add (R.succ j) k = t) (hi : ¬ R.le (R.len (R.len z)) i)
    (same : ∀ q, ¬ R.le q (R.add (R.mul k (R.len (R.len z))) i) →
      ¬ R.le (R.mul t (R.len (R.len z))) q → (Bit R w q ↔ Bit R v q))
    (bj : R.le b j) (read : Row R z t w b c) : Row R z t v b c := by
  let h := H.discrete
  rcases read with zero | ⟨ne,hc,p,hp,e,f⟩
  · exact Or.inl zero
  have kp : ¬ R.le p k := by
    intro le
    have bad := h.trans ((h.add_le b j p).mp bj)
      (show R.le (R.add j p) (R.add j k) from by
        rw [h.add_comm j p,h.add_comm j k]
        exact (h.add_le p k j).mp le)
    rw [e, ←eq] at bad
    exact h.succ_gt j ((h.add_le _ _ _).mpr bad)
  refine Or.inr ⟨ne,hc,p,hp,e,f.1,?_⟩
  intro q hq lt
  exact (same _ (Packed.before_bit H hi kp)
    (Packed.before H lt (Row.slot_lt H ne e))).symm.trans (f.2 q hq lt)

end
end SIT.Sharp
