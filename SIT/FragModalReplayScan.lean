import SIT.FragModalReplayDef
import SIT.FragDefWord
import SIT.FragPosLines

/-!
# Positive definitions of the stream and replay obligations

A bounded existential suffices to guess a premise, a variable name
or a value of the supplied lift. Quantification over every printed
line uses a scan over position indices. The only negative occurrence
of membership is in the guard for a cached implication.
-/
namespace SIT.FragModal.Replay
open FragBuss Semantics FragDef
variable {D : Type} {R : Ops D} {i : Nat}
    {H : R.Models i} {hi : 1 ≤ i} {Γ : Ctx D}
    {L : Lines.Labels H.ring.Word} {f : H.ring.Word → H.ring.Word}
    {a b r p q : WFn H Γ}

noncomputable abbrev stream (H : R.Models i) (hi : 1 ≤ i) := FragWord.stream H.ring (H.ind.weak hi)

/-- The interface used for scanning whole words. -/
structure Scan (H : R.Models i) (hi : 1 ≤ i) : Prop where
  member : ∀ {Γ : Ctx D} {p a : WFn H Γ}, WNum H Γ p → WNum H Γ a →
    Both R Γ (fun x => (stream H hi).member (p x) (a x))
  breakAt : ∀ {Γ : Ctx D} {p : WFn H Γ}, WNum H Γ p →
    Sig R Γ (fun x => (stream H hi).breakAt (p x))
  pref : ∀ {Γ : Ctx D} {r p : WFn H Γ}, WNum H Γ r → WNum H Γ p →
    Sig R Γ (fun x => ∃ z, p x = (stream H hi).cat (r x) z)
  all : ∀ {Γ : Ctx D} {p : WFn H Γ}, WNum H Γ p →
    ∀ {F : Γ.X → H.ring.Word → H.ring.Word → Prop},
    (∀ {Δ : Ctx D} {ρ : Δ.X → Γ.X}, Ext Δ Γ ρ → ∀ {r a : WFn H Δ},
      WNum H Δ r → WNum H Δ a → Sig R Δ (fun x => F (ρ x) (r x) (a x))) →
    Sig R Γ (fun x => ∀ r a, (stream H hi).segment (p x) r a → F x r a)


theorem scans (H : R.Models i) (hi : 1 ≤ i) : Scan H hi := by
  constructor
  · intro Γ p a hp ha
    exact hp.member ha hi
  · intro Γ p hp
    exact (hp.breakAt hi).yes
  · intro Γ r p hr hp
    exact (hr.pref hp hi).yes
  · intro Γ p hp F h
    exact hp.allSegment hi h

theorem Scan.members (s : Scan H hi) (hp : WNum H Γ p)
    {F : Γ.X → H.ring.Word → Prop}
    (hf : ∀ {Δ : Ctx D} {ρ : Δ.X → Γ.X}, Ext Δ Γ ρ → ∀ {a : WFn H Δ},
      WNum H Δ a → Sig R Δ (fun x => F (ρ x) (a x))) :
    Sig R Γ (fun x => ∀ a, (stream H hi).member (p x) a → F x a) := by
  refine (s.all hp (F := fun x _ a => F x a) (fun {_ _} e {_ _} _ ha => hf e ha)).congr ?_
  intro x
  exact ⟨fun g a ⟨r,h⟩ => g r a h,fun g r a h => g a ⟨r,h⟩⟩

theorem LabelSig.mp (hl : LabelSig H Γ L) (s : Scan H hi)
    (hr : WNum H Γ r) (ha : WNum H Γ a) :
    let S := stream H hi
    Sig R Γ (fun x => ∃ u, S.member (r x) u ∧
      S.member (r x) (S.cat L.impTag (S.cat u (a x)))) := by
  let S := stream H hi
  refine Sig.congr (P := fun x => ∃ u : H.ring.Word, R.le u.scale (r x).scale ∧
    S.member (r x) u ∧ S.member (r x) (S.cat L.impTag (S.cat u (a x)))) ?_ ?_
  · apply hr.scale.exWord H hi
    intro Δ ρ e u hu
    exact ((s.member (hr.lift e) hu).and
      (s.member (hr.lift e) ((hl.impTag.lift e).cat (hu.cat (ha.lift e) hi) hi))).yes
  intro x
  exact ⟨fun ⟨u,_,h⟩ => ⟨u,h⟩,fun ⟨u,h,g⟩ =>
    ⟨u,FragWord.member_scale (H.ind.weak hi) h,h,g⟩⟩

theorem LabelSig.gen (hl : LabelSig H Γ L) (s : Scan H hi)
    (hr : WNum H Γ r) (ha : WNum H Γ a) :
    let S := stream H hi
    Sig R Γ (fun x => ∃ v u, L.name v ∧ S.member (r x) u ∧
      a x = S.cat L.allTag (S.cat v u)) := by
  let S := stream H hi
  refine Sig.congr (P := fun x => ∃ v : H.ring.Word, R.le v.scale (a x).scale ∧
    ∃ u : H.ring.Word, R.le u.scale (r x).scale ∧ L.name v ∧
    S.member (r x) u ∧ a x = S.cat L.allTag (S.cat v u)) ?_ ?_
  · apply ha.scale.exWord H hi
    intro Δ ρ e v hv
    apply (hr.scale.lift e).exWord H hi
    intro Θ τ g u hu
    have j := e.comp g
    exact (hl.name j (hv.lift g)).and (((s.member (hr.lift j) hu).and
      ((ha.lift j).eq ((hl.allTag.lift j).cat ((hv.lift g).cat hu hi) hi))).yes)
  intro x
  constructor
  · exact fun ⟨v,_,u,_,h⟩ => ⟨v,u,h⟩
  rintro ⟨v,u,hv,hu,e⟩
  refine ⟨v,?_,u,FragWord.member_scale (H.ind.weak hi) hu,hv,hu,e⟩
  rw [e]
  exact H.ring.trans (FragWord.Word.left_le_cat_scale (H.ind.weak hi) v u)
    (FragWord.Word.right_le_cat_scale (H.ind.weak hi) _ _)

theorem LabelSig.ok (hl : LabelSig H Γ L) (s : Scan H hi)
    (hr : WNum H Γ r) (ha : WNum H Γ a) :
    Sig R Γ (fun x => (stream H hi).ok L (r x) (a x)) :=
  (hl.formula ha).and ((hl.axiomAt ha).or ((hl.mp s hr ha).or (hl.gen s hr ha)))

theorem LabelSig.good (hl : LabelSig H Γ L) (s : Scan H hi) (hp : WNum H Γ p) :
    Sig R Γ (fun x => (stream H hi).good ((stream H hi).ok L) (p x)) := by
  refine (s.breakAt hp).and ?_
  apply s.all hp
  intro Δ ρ e r a hr ha
  exact (hl.lift e).ok s hr ha

theorem LabelSig.accept (hl : LabelSig H Γ L) (hi : 1 ≤ i)
    (hp : WNum H Γ p) (ha : WNum H Γ a) :
    Sig R Γ (fun x => (stream H hi).accept L (p x) (a x)) := by
  let S := stream H hi
  refine (hl.good (scans H hi) hp).and ((ha.clean hi).yes.and ?_)
  refine Sig.congr (P := fun x => ∃ r : H.ring.Word, R.le r.scale (p x).scale ∧
    S.breakAt r ∧ p x = S.push r (a x)) ?_ ?_
  · apply hp.scale.exWord H hi
    intro Δ ρ e r hr
    exact ((hr.breakAt hi).and ((hp.lift e).eq (hr.push (ha.lift e) hi))).yes
  intro x
  constructor
  · exact fun ⟨r,_,h⟩ => ⟨r,h⟩
  rintro ⟨r,h,e⟩
  refine ⟨r,?_,h,e⟩
  rw [e]
  exact H.ring.trans (FragWord.Word.left_le_cat_scale (H.ind.weak hi) r (a x))
    (FragWord.Word.left_le_cat_scale (H.ind.weak hi) _ _)

/-- The test includes rejection of invalid numerical encodings. -/
theorem LabelSig.proofTest (hl : LabelSig H Γ L) (hi : 1 ≤ i) {u v : Fn Γ}
    (hu : Num R Γ u) (hv : Num R Γ v) :
    Sig R Γ (fun x => ∃ p a : H.ring.Word, p.code = u x ∧ a.code = v x ∧
      (stream H hi).accept L p a) := by
  refine Sig.congr (P := fun x => ∃ p : H.ring.Word, R.le p.scale (u x) ∧
    ∃ a : H.ring.Word, R.le a.scale (v x) ∧ p.code = u x ∧ a.code = v x ∧
      (stream H hi).accept L p a) ?_ ?_
  · apply hu.exWord H hi
    intro Δ ρ e p hp
    apply (hv.lift e).exWord H hi
    intro Θ τ g a ha
    have j := e.comp g
    exact ((hp.code.lift g).eq (hu.lift j)).yes.and ((ha.code.eq (hv.lift j)).yes.and
      ((hl.lift j).accept hi (hp.lift g) ha))
  intro x
  constructor
  · exact fun ⟨p,_,a,_,h⟩ => ⟨p,a,h⟩
  rintro ⟨p,a,e,g,h⟩
  exact ⟨p,e ▸ p.scale_le_code,a,g ▸ a.scale_le_code,e,g,h⟩

theorem LiftSig.line (hf : LiftSig H Γ f) (s : Scan H hi)
    (hq : WNum H Γ q) (ha : WNum H Γ a) :
    Sig R Γ (fun x => (stream H hi).member (q x) (f (a x))) := by
  refine Sig.congr (P := fun x => ∃ b : H.ring.Word, R.le b.scale (q x).scale ∧
    f (a x) = b ∧ (stream H hi).member (q x) b) ?_ ?_
  · apply hq.scale.exWord H hi
    intro Δ ρ e b hb
    exact (hf e (ha.lift e) hb).and (s.member (hq.lift e) hb).yes
  intro x
  exact ⟨fun ⟨_,_,e,g⟩ => e.symm ▸ g,fun g => ⟨_,FragWord.member_scale (H.ind.weak hi) g,rfl,g⟩⟩

theorem LiftSig.arrow (hf : LiftSig H Γ f) (hl : LabelSig H Γ L) (s : Scan H hi)
    (hq : WNum H Γ q) (ha : WNum H Γ a) (hb : WNum H Γ b) :
    let S := stream H hi
    Sig R Γ (fun x => S.member (q x) (S.cat L.impTag (S.cat (f (a x)) (f (b x))))) := by
  let S := stream H hi
  refine Sig.congr (P := fun x => ∃ u : H.ring.Word, R.le u.scale (q x).scale ∧
    ∃ v : H.ring.Word, R.le v.scale (q x).scale ∧
      f (a x) = u ∧ f (b x) = v ∧ S.member (q x) (S.cat L.impTag (S.cat u v))) ?_ ?_
  · apply hq.scale.exWord H hi
    intro Δ ρ e u hu
    apply (hq.scale.lift e).exWord H hi
    intro Θ τ g v hv
    have j := e.comp g
    exact (hf j (ha.lift j) (hu.lift g)).and ((hf j (hb.lift j) hv).and
      (s.member (hq.lift j) ((hl.impTag.lift j).cat ((hu.lift g).cat hv hi) hi)).yes)
  intro x
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,g⟩
    exact g
  intro g
  have le := H.ring.trans (FragWord.Word.right_le_cat_scale (H.ind.weak hi) L.impTag _)
    (FragWord.member_scale (H.ind.weak hi) g)
  exact ⟨_,H.ring.trans (FragWord.Word.left_le_cat_scale (H.ind.weak hi) _ _) le,
    _,H.ring.trans (FragWord.Word.right_le_cat_scale (H.ind.weak hi) _ _) le,rfl,rfl,g⟩

end SIT.FragModal.Replay
