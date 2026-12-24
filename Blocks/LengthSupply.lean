import Blocks.Certificates

/-!
# A bit support criterion for the original printed theory S

The construction below adapts SIT.SharpLength to retain control of the
two integers, using precisely the ambient comprehension it uses. The
domain need only contain words supported near right shifts of a length.
Induction on all the formula instances then follows in the substructure.
-/

namespace Blocks.Geometric
open SIT SIT.FragBuss SIT.Semantics SIT.FragLengthGraph SIT.FragDef SIT.Sharp
variable {D : Type} {R : Ops D} (H : R.Models 0) {m t j k p q : D}

def Along (R : Ops D) (j m : D) :=
  ∀ i, Bit R m i → ∃ u s, R.le s (R.len j) ∧ R.add (R.msp j u) s = i

include H

omit H in
private def Chain (R : Ops D) (j k : D) : Prop :=
  ∃ u, R.le u (R.len j) ∧ R.msp j u = k

omit H in
private theorem chain_def : Def2 R (Chain R) := by
  intro Γ j k hj hk
  refine hj.sharpEx (F := fun x u => R.msp (j x) u = k x) ?_
  intro Δ r e v hv
  exact ((hj.lift e).msp hv).eqS (hk.lift e)

omit H in
private def Payload (R : Ops D) (p j i : D) : Prop :=
  ∃ k, R.le k (R.len p) ∧ Chain R j k ∧
    ∃ s, R.le s (R.len p) ∧ ¬ R.le k s ∧ R.add k s = i ∧ Bit R k s

omit H in
private theorem payload_def : Def3 R (Payload R) := by
  intro Γ p j i hp hj hi
  refine hp.sharpEx (F := fun x k => Chain R (j x) k ∧
    ∃ s, R.le s (R.len (p x)) ∧ ¬ R.le k s ∧ R.add k s = i x ∧ Bit R k s) ?_
  intro Δ r e k hk
  apply (chain_def (hj.lift e) hk).and
  refine (hp.lift e).sharpEx (F := fun x s =>
    ¬ R.le (k x) s ∧ R.add (k x) s = i (r x) ∧ Bit R (k x) s) ?_
  intro Θ l f s hs
  exact ((hk.lift f).leS hs).neg.and ((((hk.lift f).add hs).eqS (hi.lift (e.comp f))).and
    (Bit.definable (hk.lift f) hs))

private theorem chain_bound (hk : Chain R j k) : R.le k j := by
  obtain ⟨u,_,rfl⟩ := hk
  exact msp_le H _ _

private theorem half_bound (x : D) : R.le (R.add (R.half x) (R.half x)) x := by
  rcases (H.half_iff _ x).mp rfl with e|e
  · rw [e]
    exact H.discrete.refl _
  exact (H.discrete.le_iff ..).mpr ⟨_,e⟩

private theorem half_lt (ne : k ≠ R.zero) : ¬ R.le k (R.half k) := by
  intro le
  have e : R.half k = R.zero := by
    apply H.discrete.antisymm _ (H.discrete.least _)
    apply (H.discrete.add_le _ _ (R.half k)).mpr
    rw [H.discrete.zero_add]
    apply H.discrete.trans (half_bound H k) le
  rw [e] at le
  exact ne (H.discrete.antisymm le (H.discrete.least _))

private theorem chain_half (hk : Chain R j k) (ne : k ≠ R.zero) : Chain R j (R.half k) := by
  obtain ⟨u,_,rfl⟩ := hk
  exact ⟨_,H.discrete.discrete (mt (msp_cut H).mpr ne),H.toBasic.msp_succ ..⟩

private theorem chain_space {l : D} (hk : Chain R j k) (hl : Chain R j l) (lt : ¬ R.le l k) :
    R.le (R.add k k) l := by
  obtain ⟨u,_,rfl⟩ := hk
  obtain ⟨v,_,rfl⟩ := hl
  have h : ¬ R.le u v := by
    intro le
    obtain ⟨z,rfl⟩ := (H.discrete.le_iff ..).mp le
    rw [msp_add H] at lt
    exact lt (msp_le H _ _)
  obtain ⟨z,rfl⟩ := (H.discrete.le_iff ..).mp (H.discrete.discrete h)
  rw [msp_add H,H.toBasic.msp_succ]
  apply H.discrete.trans _ (half_bound H _)
  rw [← H.add_eq,← H.add_eq]
  exact H.ring.add_le_add (msp_le H ..) (msp_le H ..)

private theorem payload_iff {s : D} (hp : H.lenOps.Jump j p) (hk : Chain R j k)
    (hs : ¬ R.le k s) : Payload R p j (R.add k s) ↔ Bit R k s := by
  have le : R.le k (R.len p) := H.discrete.trans (chain_bound H hk)
    ((H.discrete.le_iff ..).mpr ⟨_,((jump_succ H).mp hp).2.symm⟩)
  refine ⟨?_,fun b => ⟨k,le,hk,s,H.ring.trans (H.ring.le_of_lt hs) le,hs,rfl,b⟩⟩
  rintro ⟨l,_,hl,u,_,hu,eq,b⟩
  have lt {a b : D} (h : ¬ R.le a b) : ¬ R.le (R.add a a) (R.add a b) := by
    rw [← H.add_eq,← H.add_eq]
    exact (H.ring.add_lt_left ..).mpr h
  have e : l = k := by
    apply H.discrete.antisymm
    · exact Classical.byContradiction fun n => lt hs
        (H.discrete.trans (chain_space H hk hl n) ((H.discrete.le_iff ..).mpr ⟨_,eq⟩))
    · exact Classical.byContradiction fun n => lt hu
        (H.discrete.trans (chain_space H hl hk n) ((H.discrete.le_iff ..).mpr ⟨_,eq.symm⟩))
  subst l
  rw [← H.add_eq,← H.add_eq] at eq
  exact (H.ring.add_left_cancel eq) ▸ b

theorem build (hp : H.lenOps.Jump j p) :
    ∃ m t, Along R j m ∧ Along R j t ∧ H.ring.Pow p ∧ Mark H m p ∧ Field H t p j ∧
      Good H m t := by
  obtain ⟨m,hm,read⟩ := bitComp1 H (F := Chain R) chain_def j (a := p) (H.discrete.refl _)
  obtain ⟨t,ht,readT⟩ := bitComp2 H (F := Payload R) payload_def p j
    (a := R.mul p p) (H.discrete.refl _)
  have marked {k q : D} (hq : H.lenOps.Jump k q) : Mark H m q ↔ Chain R j k := by
    rw [mark_bit H hq]
    by_cases lt : R.le (R.len p) k
    · refine iff_of_false (fun b => bit_lt H b (H.discrete.trans hm lt)) ?_
      rw [((jump_succ H).mp hp).2] at lt
      exact fun c => H.discrete.succ_gt _ (H.discrete.trans lt (chain_bound H c))
    exact read _ lt
  have fits {k : D} (c : Chain R j k) : R.le k (R.len p) :=
    H.discrete.trans (chain_bound H c)
      ((H.discrete.le_iff ..).mpr ⟨_,((jump_succ H).mp hp).2.symm⟩)
  have field {k q : D} (hq : H.lenOps.Jump k q) (c : Chain R j k) : Field H t q k := by
    apply (field_bits H hq).mpr
    refine ⟨len_le H k,fun s hs => ?_⟩
    have lk := chain_bound H c
    have le : R.le (R.add k s) (R.add j j) := by
      rw [← H.add_eq,← H.add_eq]
      exact H.ring.add_le_add lk (H.ring.trans (H.ring.le_of_lt hs) lk)
    have lt : ¬ R.le (R.len (R.mul p p)) (R.add k s) := by
      rw [((jump_succ H).mp (jump_mul H hp hp)).2]
      exact fun h => H.discrete.succ_gt _ (H.discrete.trans h le)
    exact (readT _ lt).trans (payload_iff H hp c hs)
  have root : Chain R j j := ⟨_,H.discrete.least _,H.toBasic.msp_zero j⟩
  have am : Along R j m := by
    intro i b
    have c := (read i (fun l => bit_lt H b (H.discrete.trans hm l))).mp b
    obtain ⟨u,_,e⟩ := c
    exact ⟨u,R.zero,H.discrete.least _,by rw [e,H.discrete.add_zero]⟩
  have at' : Along R j t := by
    intro i b
    have c := (readT i (fun l => bit_lt H b (H.discrete.trans ht l))).mp b
    obtain ⟨k,_,⟨u,hl,hu⟩,s,_,_,eq,bit⟩ := c
    have lk := H.len_mono (chain_bound H (show Chain R j k from ⟨u,hl,hu⟩))
    exact ⟨u,s,H.discrete.trans (H.ring.le_of_lt (bit_lt H bit)) lk,by rw [hu]; exact eq⟩
  refine ⟨m,t,am,at',jump_pow H hp,(marked hp).mpr root,field hp root,?_⟩
  intro q pow mark
  obtain ⟨k,hk⟩ := pow_jump H pow
  have c := (marked hk).mp mark
  refine ⟨k,field hk c,?_⟩
  by_cases z : k = R.zero
  · rw [← H.emb_zero] at z
    exact Or.inl ⟨hk.unique (z.symm ▸ H.lenOps.jump_zero),z⟩
  have u := chain_half H c z
  obtain ⟨v,_,hv,_⟩ := H.bit_power (fits u)
  exact Or.inr ⟨v,R.half k,jump_pow H hv,(hv.lt_iff hk).mpr (half_lt H z),
    (marked hv).mpr u,field hv u,link_half H hk hv rfl⟩


end Blocks.Geometric

namespace Blocks.Domain
open SIT SIT.FragBuss SIT.Semantics SIT.FragLengthGraph SIT.Sharp Blocks.Geometric
variable {D : Type} {R : Ops D} (U : Domain R) (H : R.Models 0)

def GeometricWords := ∀ {x m}, U.mem x → Along R (R.len x) m → U.mem m

include H in
theorem length_interpretation (support : U.GeometricWords) :
    FragPresentation.Means U.ops lengthF := by
  apply U.means H
  intro x p hp
  obtain ⟨m,t,hm,ht,g⟩ := build H hp
  exact ⟨m,t,support x.2 hm,support x.2 ht,g⟩

include H in
theorem model (full : U.Lengths) (support : U.GeometricWords) :
    RelModels U.ops.graphs :=
  U.printed H full (U.length_interpretation H support)

end Blocks.Domain

