import SIT.FragModalLabels

/-!
# Literal labels on a single expanded model

A relational code test must agree with the given word algorithm on all
inputs, including codes outside the sentinel domain. Modelwise agreement
suffices for D1, D2 and the interpretation of the polynomial sentence.
A finite library replaces the abstract replay templates by local matches.
-/
namespace SIT.FragModal.Replay
open FragBuss FragDef Semantics FragCheck.Pattern Graph Fixed Form Words

variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {hi : 1 ≤ i}
    {T : Theory} {pos : T.Positive} {L : Lines.Labels H.ring.Word}
    {t : Test} {A U : Fm}

def Reading (H : R.Models i) (hi : 1 ≤ i) (t : Test) (L : Lines.Labels H.ring.Word) :=
  ∀ σ, R.graphs.sat σ t.check ↔ Checks H hi L (σ 3) (σ 2)

namespace Reading
variable (h : Reading H hi t L)
include h

theorem atCodes (p a : D) : TestAt t R.graphs p a ↔ Checks H hi L p a := by
  let σ : Val D := fun j => if j = 3 then p else a
  exact (sat_test t R.graphs σ).symm.trans (h σ)

theorem cert (p : D) (A : Fm) : Certified H.ring.toStandard t p A ↔
    ∃ w : H.ring.Word, w.code = p ∧ (stream H hi).accept L w (H.ring.word (word A)) := by
  rw [Certified,h.atCodes]
  constructor
  · rintro ⟨x,y,hx,hy,g⟩
    have eq := FragWord.Word.code_inj (H.ind.weak hi) (hy.trans (H.ring.word_code _).symm)
    rw [eq] at g
    exact ⟨x,hx,g⟩
  · rintro ⟨x,hx,g⟩
    exact ⟨x,_,hx,H.ring.word_code _,g⟩

theorem boxed (σ : Val D) (A : Fm) :
    R.graphs.sat σ ((withChecker t).box A) ↔
      ∃ w, (stream H hi).accept L w (H.ring.word (word A)) := by
  rw [sat_box H.ring.toStandard]
  simp only [HasProof,h.cert]
  exact ⟨fun ⟨_,w,_,g⟩ => ⟨w,g⟩,fun ⟨w,g⟩ => ⟨_,w,rfl,g⟩⟩

theorem d1 (anchors : Anchors H.ring T L) (ha : T.Proves A) :
    R.graphs.Valid ((withChecker t).box A) := by
  obtain ⟨p,hp⟩ := FragCheck.provable_iff_check.mp ha
  intro σ
  exact (sat_box H.ring.toStandard t A σ).mpr ⟨H.ring.emb p,
    (h.atCodes _ _).mpr ((accept_iff H.ring (H.ind.weak hi) anchors p _).mpr hp)⟩

theorem d2 (anchors : Anchors H.ring T L) (A B : Fm) :
    R.graphs.Valid (imp ((withChecker t).box (imp A B))
      (imp ((withChecker t).box A) ((withChecker t).box B))) := by
  intro σ
  rw [Str.sat,Str.sat,h.boxed,h.boxed,h.boxed]
  rintro ⟨p,hp⟩ ⟨q,hq⟩
  rw [word_imp H.ring (H.ind.weak hi) anchors] at hp
  exact ⟨_,(stream H hi).accept_mp _ hp hq
    ((anchors.form (H.ring.word_code _)).mpr ⟨B,rfl⟩)
    (FragWord.word_clean H.ring (H.ind.weak hi) B)⟩

theorem d3 {d : Nat} (pr : R.graphs.Valid (UniformB.replaySentence t A d)) :
    R.graphs.Valid (imp ((withChecker t).box A) ((withChecker t).box ((withChecker t).box A))) := by
  intro σ
  rw [Str.sat,h.boxed,h.boxed]
  rintro ⟨w,hw⟩
  obtain ⟨q,_,g⟩ := (sat_replay t H.ring A d σ).mp (pr σ) w.code
    ((h.cert _ _).mpr ⟨w,rfl,hw⟩)
  obtain ⟨v,_,hv⟩ := (h.cert q _).mp g
  exact ⟨v,hv⟩

end Reading

section Instances

variable {base : R.graphs.Models T.axioms} {schema : FragCalc.Induction T.allowed R.graphs}
    {g : Syntax (Model.ofBuss (T := T) H base schema)} {P : Plan} {kit : List (Rule pos)}

noncomputable def Plan.read (P : Plan) (H : R.Models i) (hi : 1 ≤ i)
    (t a : H.ring.Word) := P.lifted (H.weaken hi) t a

def Plan.model (H : R.Models i) (hi : 1 ≤ i) := tableModel (H.weaken hi)

/-- These obligations concern a single key extension and the interpretation
of a completed table. The proof templates are the fixed finite library.
No bound or existence of the replayed proof is assumed here. -/
structure Instances (P : Plan) (kit : List (Rule pos)) (H : R.Models i) (hi : 1 ≤ i)
    {base : R.graphs.Models T.axioms} {schema : FragCalc.Induction T.allowed R.graphs}
    (g : Syntax (Model.ofBuss (T := T) H base schema)) (A U : Fm) (p : H.ring.Word) : Prop where
  children : P.tree.Defined (Plan.model H hi)
  tests : P.spec.Defined (Plan.model H hi)
  init : P.spec.aux (Plan.model H hi) (P.cap (H.weaken hi) p) p
    (stream H hi).empty (stream H hi).empty
  next : FragTable.LocalStep P.tree P.depth P.rowCost P.spec (Plan.model H hi)
    (P.cap (H.weaken hi) p) p
  extract : ∀ t s,
    (stream H hi).checked (P.spec.row (Plan.model H hi) (P.cap (H.weaken hi) p) p) t →
    (∀ a, P.tree.marked (Plan.model H hi) (P.cap (H.weaken hi) p) p (P.depth+1) a ↔
      ∃ b, (stream H hi).lookup t a b) →
    P.spec.aux (Plan.model H hi) (P.cap (H.weaken hi) p) p t s →
    Good pos (g.labels pos) s ∧
    Matches kit g (P.read H hi t) P.lineCost P.lineCost P.lineCost p s ∧
    (∀ b, (stream H hi).lookup t (H.ring.word (word A)) b →
      P.fill (H.weaken hi) b = H.ring.word (word U))

theorem Instances.ready {p : H.ring.Word} (h : Instances P kit H hi g A U p)
    (c : Closed pos g)
    (labels : ∀ Γ, LabelBoth H Γ (g.labels pos))
    (src : (stream H hi).accept (g.labels pos) p (H.ring.word (word A)))
    {K : Nat} (rate : UniformRate kit P.lineCost P.lineCost K) :
    Ready H base schema pos (g.labels pos) A U P.budget (K+P.lineCost) p := by
  let m := Model.ofBuss (T := T) H base schema
  let v := H.weaken hi
  have cap : R.le (FragTable.cap P.depth P.rowCost (Plan.model H hi) p) (P.cap v p) :=
    power_le_power (m := m) p P.enough
  obtain ⟨t,_,s,hs,checked,keys,aux⟩ := FragTable.build h.children h.tests cap h.init h.next
  obtain ⟨initial,matched,last⟩ := h.extract t s checked keys aux
  let Γ : Ctx D := ⟨Unit,0,fun _ _ => True,fun _ _ _ _ => trivial⟩
  have hx : Γ.sat (fun _ => R.zero) () := trivial
  apply Ctx.withWord (H := H) hx t
  intro Δ ρ e τ y hy ht
  refine ⟨Δ,τ,y,P.read H hi t,s,hy,(labels Δ).sig,?_,
     matched.templates c rate,initial,hs,?_⟩
  · intro Θ ψ j a b ha hb
    have hw : WNum v Δ (fun _ => t) := ⟨ht.scale,ht.raw⟩
    exact LiftSig.tablePrint (Nat.le_refl 1) hw checked.2.1 P.lift j
      (a := a) (b := b) ⟨ha.scale,ha.raw⟩ ⟨hb.scale,hb.raw⟩
  · have line := (stream H hi).accept_member _ src
    have mark := P.tree.marked_root (m := Plan.model H hi) (P.cap v p) (P.depth+1) line
    obtain ⟨b,hb⟩ := (keys _).mp mark
    exact (congrArg (P.fill v) (value_of_lookup (stream H hi) checked.2.1 hb)).trans (last b hb)

end Instances
end SIT.FragModal.Replay
