import SIT.SharpQueue

/-!
# Least eligible source of a literal key

Each original slot is identified by its start i and the key length a.
The raw slots need not contain distinct words. Equality compares only
length-bounded token positions. The representative remains an original
slot, with no new charge assigned to an additional copy.
-/
namespace SIT.Sharp.Queue
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D}

structure RawSource (R : Ops D) (z sep n : D) (K : Test D) (L : Letters D) : Prop where
  small : ∀ {i a}, K i a → R.le i (R.len z) ∧ R.le a (R.len z)
  room : ∀ {i a j}, K i a → R.le j a → ¬R.le n (R.add i j)
  disjoint : ∀ {i a j b k d}, K i a → K j b → R.le k a → R.le d b →
    R.add i k = R.add j d → i=j ∧ a=b ∧ k=d
  token : ∀ {i a j}, K i a → ¬R.le a j → ∃ d, R.le d (R.len z) ∧ L i j d ∧ d ≠ sep
  single : ∀ {i a j d e}, K i a → ¬R.le a j → L i j d → L i j e → d=e

def Same (R : Ops D) (z : D) (L : Letters D) (a i j : D) :=
  ∀ k, R.le k (R.len z) → ¬R.le a k →
    ∀ d, R.le d (R.len z) → (L i k d ↔ L j k d)

def Rep (R : Ops D) (z : D) (K : Test D) (L : Letters D) (i a : D) :=
  K i a ∧ ∀ j, R.le j (R.len z) → K j a → Same R z L a i j → R.le i j

section
variable {z sep n i j k a d : D} {K : Test D} {L : Letters D}

theorem Same.refl (R : Ops D) (z : D) (L : Letters D) (a i : D) : Same R z L a i i :=
  fun _ _ _ _ _ => Iff.rfl

theorem Same.symm (h : Same R z L a i j) : Same R z L a j i :=
  fun _ p q _ r => (h _ p q _ r).symm

theorem Same.trans (u : Same R z L a i j) (v : Same R z L a j k) : Same R z L a i k :=
  fun _ p q _ r => (u _ p q _ r).trans (v _ p q _ r)

variable (H : R.Models 0) (raw : RawSource R z sep n K L)

include H raw in
theorem RawSource.same_iff (hi : K i a) (hj : K j a) :
    Same R z L a i j ↔ (∀ k, ¬R.le a k → ∃ d, L i k d ∧ L j k d) := by
  constructor
  · intro h p lt
    have le := H.discrete.trans ((H.discrete.total ..).resolve_right lt) (raw.small hi).2
    obtain ⟨c,bc,ok,_⟩ := raw.token hi lt
    exact ⟨_,ok,(h p le lt c bc).mp ok⟩
  · intro h p _ lt d _
    obtain ⟨e,l,r⟩ := h p lt
    exact ⟨fun f => raw.single hi lt l f ▸ r,fun f => raw.single hj lt r f ▸ l⟩

include H raw in
theorem RawSource.letter (hi : K i a) (hj : K j a) (same : Same R z L a i j)
    (lt : ¬R.le a k) : L i k d ↔ L j k d := by
  obtain ⟨c,l,r⟩ := (raw.same_iff H hi hj).mp same k lt
  exact ⟨fun f => raw.single hi lt l f ▸ r,fun f => raw.single hj lt r f ▸ l⟩

include H raw in
theorem RawSource.source : Source R z sep n (Rep R z K L) L := by
  refine ⟨fun {_ _} h => raw.small h.1,fun {_ _ _} h => raw.room h.1,
    fun {_ _ _ _ _ _} h g => raw.disjoint h.1 g.1,
    fun {_ _ _} h => raw.token h.1,fun {_ _ _ _ _} h => raw.single h.1,?_⟩
  intro i j a hi hj letters
  have same := (raw.same_iff H hi.1 hj.1).mpr letters
  exact H.discrete.antisymm (hi.2 _ (raw.small hj.1).1 hj.1 same)
    (hj.2 _ (raw.small hi.1).1 hi.1 same.symm)

include H raw in
theorem RawSource.unique (hi : Rep R z K L i a) (hj : Rep R z K L j a)
    (same : Same R z L a i j) : i = j :=
  (raw.source H).literal hi hj ((raw.same_iff H hi.1 hj.1).mp same)
end

variable {Γ : Ctx D} {x : Γ.X} {σ : Val D}
    {z a i j : Fn Γ} {K : Γ.X → Test D} {L : Γ.X → Letters D}

theorem Same.defn (hz : Num R Γ z) (hL : TransDef R Γ L)
    (ha : Num R Γ a) (hi : Num R Γ i) (hj : Num R Γ j) :
    Pred R Γ (fun y => Same R (z y) (L y) (a y) (i y) (j y)) := by
  unfold Same
  apply hz.sharpAll
  intro Δ r e k hk
  apply ((ha.lift e).leS hk).neg.imp
  apply (hz.lift e).sharpAll
  intro Θ t f c hc
  let g := e.comp f
  exact (hL g (hi.lift g) (hk.lift f) hc).iff (hL g (hj.lift g) (hk.lift f) hc)

theorem Rep.defn (hz : Num R Γ z) (hK : RuleDef R Γ K) (hL : TransDef R Γ L) :
    RuleDef R Γ (fun y => Rep R (z y) (K y) (L y)) := by
  intro Δ r e i a hi ha
  unfold Rep
  apply (hK e hi ha).and
  apply (hz.lift e).sharpAll
  intro Θ t f j hj
  let g := e.comp f
  exact (hK g hj (ha.lift f)).imp
    ((Same.defn (hz.lift g) (hL.lift g) (ha.lift f) (hi.lift f) hj).imp
      ((hi.lift f).leS hj))

theorem RawSource.covers (H : R.Models 0) (hx : Γ.sat σ x) (hz : Num R Γ z)
    (hK : RuleDef R Γ K) (hL : TransDef R Γ L) {sep n i a : D}
    (raw : RawSource R (z x) sep n (K x) (L x)) (hia : K x i a) :
    ∃ j, Rep R (z x) (K x) (L x) j a ∧ Same R (z x) (L x) a i j := by
  let P := fun (y : Γ.push.push.X) j =>
    K y.1.1 j y.2 ∧ Same R (z y.1.1) (L y.1.1) y.2 y.1.2 j
  let e := Γ.push.ext.comp Γ.push.push.ext
  let g := Γ.ext.comp e
  have hi := (Num.last R Γ).lift e
  have ha := (Num.last R Γ.push).lift Γ.push.push.ext
  have hj := Num.last R Γ.push.push
  have sharp : Pred R Γ.push.push.push (fun y => P y.1 y.2) :=
    (hK g hj ha).and (Same.defn (hz.lift g) (hL.lift g) ha hi hj)
  obtain ⟨j,_,⟨r,same⟩,minimal⟩ := least H (F := P) (Ctx.assign (Ctx.assign hx i) a)
    sharp (raw.small hia).1 ⟨hia,Same.refl R (z x) (L x) a i⟩
  refine ⟨j,⟨r,?_⟩,same⟩
  intro k _ key eq
  exact Classical.byContradiction fun lt => minimal _ lt ⟨key,same.trans eq⟩

end SIT.Sharp.Queue
