import SIT.FragCheckSig
import SIT.FragPosLines

/-!
# The two-sided word and code tests for Hilbert proofs

At positive levels, every line is found by a scan over sharp positions.
A minor premise occurs as a segment of the already written proof. A
generalizing variable and body occur in the conclusion. These facts
eliminate the remaining unrestricted searches from the proof check.
-/

namespace SIT.FragDef
open FragBuss Semantics Words FragCheck.Pattern

variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {Γ : Ctx D}
    {L : Lines.Labels H.ring.Word} {g : Syntax H.toGraphModel}
    {p a : WFn H Γ} {n t : Fn Γ}

private theorem member_occurs {W : Type} {s : Lines.Stream W} {u p : W}
    (h : s.member p u) : Occurs s u p := by
  obtain ⟨r,_,_,v,rfl⟩ := h
  exact ⟨r,s.cat s.sep v,by rw [s.assoc,s.assoc]⟩

theorem LabelBoth.mp (hl : LabelBoth H Γ L) (hi : 1 ≤ i) (hp : WNum H Γ p)
    (ha : WNum H Γ a) :
    Both R Γ (fun x =>
      let s := FragWord.stream H.ring (H.ind.weak hi)
      ∃ u, s.member (p x) u ∧ s.member (p x) (s.cat L.impTag (s.cat u (a x)))) := by
  let s := FragWord.stream H.ring (H.ind.weak hi)
  refine (hp.factor hi (F := fun x u => s.member (p x) u ∧
    s.member (p x) (s.cat L.impTag (s.cat u (a x)))) ?_).congr ?_
  · intro Δ r e u hu
    exact ((hp.lift e).member hu hi).and
      ((hp.lift e).member ((hl.impTag.lift e).cat (hu.cat (ha.lift e) hi) hi) hi)
  · intro x
    exact ⟨fun ⟨u,_,h⟩ => ⟨u,h⟩,fun ⟨u,h,k⟩ => ⟨u,member_occurs h,h,k⟩⟩

theorem LabelBoth.gen (hl : LabelBoth H Γ L) (hi : 1 ≤ i) (hp : WNum H Γ p)
    (ha : WNum H Γ a) :
    Both R Γ (fun x =>
      let s := FragWord.stream H.ring (H.ind.weak hi)
      ∃ v u, L.name v ∧ s.member (p x) u ∧ a x = s.cat L.allTag (s.cat v u)) := by
  let s := FragWord.stream H.ring (H.ind.weak hi)
  refine (ha.subword hi (G := fun x t v u => t = L.allTag ∧ L.name v ∧ s.member (p x) u)
    ?_).congr ?_
  · intro Δ r e t v u ht hv hu
    exact (ht.eq (hl.allTag.lift e)).and ((hl.name e hv).and ((hp.lift e).member hu hi))
  · intro x
    constructor
    · rintro ⟨t,v,u,h,rfl,hv,hu⟩
      exact ⟨v,u,hv,hu,h.trans (s.assoc _ _ _)⟩
    · rintro ⟨v,u,hv,hu,h⟩
      exact ⟨L.allTag,v,u,h.trans (s.assoc _ _ _).symm,rfl,hv,hu⟩

theorem LabelBoth.ok (hl : LabelBoth H Γ L) (hi : 1 ≤ i) (hp : WNum H Γ p)
    (ha : WNum H Γ a) :
    Both R Γ (fun x => (FragWord.stream H.ring (H.ind.weak hi)).ok L (p x) (a x)) := by
  have e : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩
  exact (hl.form e ha).and ((hl.ax e ha).or ((hl.mp hi hp ha).or (hl.gen hi hp ha)))

theorem LabelBoth.good (hl : LabelBoth H Γ L) (hi : 1 ≤ i) (hp : WNum H Γ p) :
    Both R Γ (fun x =>
      let s := FragWord.stream H.ring (H.ind.weak hi)
      s.good (s.ok L) (p x)) := by
  refine (hp.breakAt hi).and ?_
  apply hp.eachSegment hi (F := fun _ r a => (FragWord.stream H.ring (H.ind.weak hi)).ok L r a)
  intro Δ r e u a hu ha
  exact (hl.lift e).ok hi hu ha

theorem LabelBoth.accept (hl : LabelBoth H Γ L) (hi : 1 ≤ i) (hp : WNum H Γ p)
    (ha : WNum H Γ a) :
    Both R Γ (fun x => (FragWord.stream H.ring (H.ind.weak hi)).accept L (p x) (a x)) := by
  let s := FragWord.stream H.ring (H.ind.weak hi)
  refine (hl.good hi hp).and ((ha.clean hi).and ?_)
  refine (hp.subword hi (G := fun x r u v => s.breakAt r ∧ u = a x ∧ v = s.sep) ?_).congr ?_
  · intro Δ r e w u v hw hu hv
    exact (hw.breakAt hi).and ((hu.eq (ha.lift e)).and (hv.eq (WNum.sep H Δ)))
  · intro x
    constructor
    · rintro ⟨r,u,v,h,hr,rfl,rfl⟩
      exact ⟨r,hr,h⟩
    · rintro ⟨r,hr,h⟩
      exact ⟨r,a x,s.sep,h,hr,rfl,rfl⟩

def Checks (H : R.Models i) (hi : 1 ≤ i) (L : Lines.Labels H.ring.Word) (p a : D) : Prop :=
  ∃ u v : H.ring.Word, u.code = p ∧ v.code = a ∧
    (FragWord.stream H.ring (H.ind.weak hi)).accept L u v

theorem LabelBoth.codes (hl : LabelBoth H Γ L) (hi : 1 ≤ i) (hn : Num R Γ n) (ht : Num R Γ t) :
    Both R Γ (fun x => Checks H hi L (n x) (t x)) := by
  let s := FragWord.stream H.ring (H.ind.weak hi)
  refine (hn.readWord H hi (F := fun x u => ∃ v : H.ring.Word, v.code = t x ∧ s.accept L u v)
    ?_).congr ?_
  · intro Δ r e u hu
    apply (ht.lift e).readWord H hi (F := fun x v => s.accept L (u x) v)
    intro Θ t f v hv
    exact (hl.lift (e.comp f)).accept hi (hu.lift f) hv
  · intro x
    exact ⟨fun ⟨u,h,v,k,l⟩ => ⟨u,v,h,k,l⟩,fun ⟨u,v,h,k,l⟩ => ⟨u,h,v,k,l⟩⟩

theorem Delta.proof (hi : 1 ≤ i)
    (form : Delta H g.form) (name : Delta H g.name) (matrix : Delta H g.matrix)
    (hn : Num R Γ n) (ht : Num R Γ t) :
    Both R Γ (fun x => Checks H hi (g.labels (positive hi)) (n x) (t x)) :=
  (Delta.labels (g := g) hi Γ form name matrix).codes hi hn ht

theorem checks_standard (hi : 1 ≤ i) (h : Correct g) (p a : Nat) :
    Checks H hi (g.labels (positive hi)) (H.ring.emb p) (H.ring.emb a) ↔
    FragCheck.checkCode (FragRank.test i) Arithmetic.base p a = true :=
  Correct.accept (positive hi) h p a

end SIT.FragDef
