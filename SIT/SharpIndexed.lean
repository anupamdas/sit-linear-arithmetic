import SIT.SharpSchedule
import SIT.SharpQueueSource

/-!
# The sorted tape indexed by all original slots

Literal copies can look up their record directly by `Record`. The
representative choice need not be repeated in a later tape rule. A
shorter key has finished before the longer record even starts.
-/
namespace SIT.Sharp.Queue
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D}

structure Indexed (R : Ops D) (z sep n : D) (K : Test D) (L : Letters D) (W : Test D) : Prop where
  raw : RawSource R z sep n K L
  small : R.le (R.succ n) (R.len z)
  letters : ∀ {s d e}, W s d → W s e → d = e
  covers : ∀ {i a}, K i a → Done R z sep L W (R.succ n) i a
  valid : ∀ s, ¬ R.le (R.succ n) s → W s sep → ∃ i a p, K i a ∧ Record R z sep L W i a p s
  unique : ∀ {i a p s q t}, K i a → ¬R.le (R.succ n) s → ¬R.le (R.succ n) t →
    Record R z sep L W i a p s → Record R z sep L W i a q t → p=q ∧ s=t
  precedes : ∀ {i a p s j b}, ¬R.le (R.succ n) s → K i a → Record R z sep L W i a p s →
    K j b → ¬R.le a b → Done R z sep L W p j b

section
variable {z sep n i a j b p q s t : D} {K W : Test D} {L : Letters D}
  (H : R.Models 0) (h : Indexed R z sep n K L W)

theorem Same.record (same : Same R z L a i j)
    (r : Record R z sep L W i a p q) : Record R z sep L W j a p q := by
  refine ⟨r.1,r.2.1,r.2.2.1,?_⟩
  intro k bk lt
  obtain ⟨d,bd,l,w⟩ := r.2.2.2 k bk lt
  exact ⟨d,bd,(same _ bk lt _ bd).mp l,w⟩

theorem Same.done (same : Same R z L a i j)
    (r : Done R z sep L W s i a) : Done R z sep L W s j a := by
  obtain ⟨u,bu,v,bv,lt,r⟩ := r
  exact ⟨u,bu,v,bv,lt,same.record r⟩

include h in
theorem Indexed.same (hi : K i a) (hs : ¬R.le (R.succ n) s) (ht : ¬R.le (R.succ n) t)
    (r : Record R z sep L W i a p s) (g : Record R z sep L W j a q t)
    (same : Same R z L a i j) : p = q ∧ s = t :=
  h.unique hi hs ht r (same.symm.record g)

include H h in
theorem Indexed.equal (hi : K i a) (hj : K j a)
    (r : Record R z sep L W i a p s) (g : Record R z sep L W j a p s) :
    Same R z L a i j := by
  apply (h.raw.same_iff H hi hj).mpr
  intro k lt
  have bk := H.discrete.trans ((H.discrete.total ..).resolve_right lt) (h.raw.small hi).2
  obtain ⟨d,_,l,u⟩ := r.2.2.2 _ bk lt
  obtain ⟨e,_,v,w⟩ := g.2.2.2 _ bk lt
  exact ⟨_,l,(h.letters w u) ▸ v⟩

include H h in
theorem Indexed.earlier (hs : ¬R.le (R.succ n) s) (ht : ¬R.le (R.succ n) t)
    (hi : K i a) (r : Record R z sep L W i a p s)
    (hj : K j b) (g : Record R z sep L W j b q t) (lt : ¬R.le a b) :
    ¬R.le p t := by
  obtain ⟨u,_,v,_,lv,rec'⟩ := h.precedes hs hi r hj lt
  have up : ¬R.le (R.succ n) v :=
    fun bad => lv (H.discrete.trans r.1.1
      (H.discrete.trans ((H.discrete.total ..).resolve_right hs) bad))
  rw [(h.unique hj ht up g rec').2]
  exact lv

include H h in
theorem Indexed.disjoint (hs : ¬R.le (R.succ n) s)
    (r : Record R z sep L W i a p s) (g : Record R z sep L W j b q t)
    (lt : ¬R.le t s) : ¬R.le q s := by
  intro bad
  have bs := H.discrete.trans ((H.discrete.total ..).resolve_right hs) h.small
  exact g.1.2.2 _ bs bad lt r.2.1

end

variable {Γ : Ctx D} {x : Γ.X} {σ : Val D}
  {z sep n u : Fn Γ} {K : Γ.X → Test D} {L : Γ.X → Letters D}

theorem index (H : R.Models 0) (hx : Γ.sat σ x)
    (hz : Num R Γ z) (hsep : Num R Γ sep) (hn : Num R Γ n) (hu : Num R Γ u)
    (hK : RuleDef R Γ K) (hL : TransDef R Γ L)
    (raw : RawSource R (z x) (sep x) (n x) (K x) (L x))
    (small : R.le (R.succ (n x)) (R.len (z x))) {a : D}
    (cap : R.le (R.mul (R.succ (n x)) (R.len (u x))) (R.len a))
    (ne : sep x ≠ R.zero) (sepSize : R.le (sep x) (R.len (z x)))
    (sepFits : R.le (R.len (sep x)) (R.len (u x)))
    (letters : ∀ {i a j d}, K x i a → ¬R.le a j → L x i j d → R.le (R.len d) (R.len (u x))) :
    ∃ w, R.le (R.len w) (R.mul (R.succ (n x)) (R.len (u x))) ∧
      Indexed R (z x) (sep x) (n x) (K x) (L x) (Cell R (z x) (u x) (R.succ (n x)) w) := by
  have src := raw.source H
  obtain ⟨w,budget,tape⟩ := schedule H (K := fun y => Rep R (z y) (K y) (L y))
    hx hz hsep hn hu (Rep.defn hz hK hL) hL src small cap ne sepSize sepFits
    (fun {_ _ _ _} hi => letters hi.1)
  refine ⟨w,budget,raw,small,fun {_ _ _} => Cell.unique H,?_,?_,?_,?_⟩
  · intro i a key
    obtain ⟨j,r,same⟩ := raw.covers H hx hz hK hL key
    exact same.symm.done (tape.covers r)
  · intro s hs w
    obtain ⟨i,a,p,key,rec'⟩ := tape.valid s hs w
    exact ⟨i,a,p,key.1,rec'⟩
  · intro i a p s q t key hs ht rec₁ rec₂
    obtain ⟨j,r,same⟩ := raw.covers H hx hz hK hL key
    exact tape.unique H r hs ht (same.record rec₁) (same.record rec₂)
  · intro i a p s j b hs hi rec' hj lt
    obtain ⟨i',u,same⟩ := raw.covers H hx hz hK hL hi
    obtain ⟨j',v,same'⟩ := raw.covers H hx hz hK hL hj
    exact same'.symm.done (tape.precedes H src hs u (same.record rec') v (.inl lt))

end SIT.Sharp.Queue
