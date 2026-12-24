import SIT.WordLast
import SIT.WordInduction
import SIT.Within
import SIT.ScanSizeDef
import SIT.ModelCredits

/-!
# The bounded replay invariant

The output extends the certificate proof and contains the lift of each
processed line. Every processed implication whose two sides occur in
the source also has its reusable implication. This includes every major
premise of every MP, independently of the number of future uses.
-/

namespace SIT.WordReplay
open Semantics RingOps Scan UniformB
open Param (Model Ctx Ext Proj WFun Fun Family)

variable {m : Model}

def arrow (L : Lines.Labels m.R.Word) (a b : m.R.Word) := L.impTag ⋄ a ⋄ b

def Covers (L : Lines.Labels m.R.Word) (f : m.R.Word → m.R.Word)
    (p r q : m.R.Word) :=
  let S := m.R.stream m.ind
  (∀ a, S.member r a → S.member q (f a)) ∧
  (∀ a, S.member p a → ∀ b, S.member p b →
    S.member r (arrow L a b) → S.member q (arrow L (f a) (f b)))

def limit (C : Nat) (s r : m.R.Word) := m.R.mulFn s.scale (power m r.scale C)

def State (L : Lines.Labels m.R.Word) (f : m.R.Word → m.R.Word)
    (C : Nat) (p s r q : m.R.Word) :=
  let S := m.R.stream m.ind
  Pref s q ∧ S.good (S.ok L) q ∧ Covers L f p r q ∧ m.M.le q.scale (limit C s r)

def Stage (L : Lines.Labels m.R.Word) (f : m.R.Word → m.R.Word)
    (C : Nat) (p s : m.R.Word) (n : m.D) (r : m.R.Word) :=
  Pref r p → (m.R.stream m.ind).breakAt r → m.M.le (limit C s r) n ∧
    ∃ q : m.R.Word, m.M.le q.scale n ∧ State L f C p s r q

variable {Γ : Ctx} {p r s q a : WFun Γ} {n : Fun Γ} {L : Family}

abbrev Transform (Γ : Ctx) := ∀ m, Γ.X m → m.R.Word → m.R.Word

def LiftDef (Γ : Ctx) (f : Transform Γ) :=
  ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {a : WFun Δ}, WNum Δ a →
    WordGraph Δ (fun m x => f m (ρ m x) (a m x))

theorem pref_def (k : Constants Γ) (hr : WNum Γ r) (hp : WNum Γ p) :
    Pred Γ (fun m x => Pref (r m x) (p m x)) := by
  refine Pred.congr (p := fun m x => ∃ z : m.R.Word, m.M.le z.scale (p m x).scale ∧
    p m x = r m x ⋄ z) ?_ ?_
  · apply Pred.exWord k hp.scale
    intro Δ ρ e z hz
    exact (hp.lift e).cat (hr.lift e) hz
  · intro m x
    constructor
    · exact fun ⟨z,_,he⟩ => ⟨z,he⟩
    · rintro ⟨z,he⟩
      exact ⟨z,he.symm ▸ Word.right_le_cat_scale m.ind _ z,he⟩

theorem allMembers (k : Constants Γ) (hp : WNum Γ p)
    {P : ∀ m, Γ.X m → m.R.Word → Prop}
    (h : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {a : WFun Δ},
      WNum Δ a → Pred Δ (fun m x => P m (ρ m x) (a m x))) :
    Pred Γ (fun m x => ∀ a, (m.R.stream m.ind).member (p m x) a → P m x a) := by
  refine Pred.congr (p := fun m x => ∀ a : m.R.Word, m.M.le a.scale (p m x).scale →
    (m.R.stream m.ind).member (p m x) a → P m x a) ?_ ?_
  · apply Pred.allWord k hp.scale
    intro Δ ρ e a ha
    exact ((hp.lift e).member ha (k.lift e)).imp (h e ha)
  · intro m x
    exact ⟨fun h a ha => h a (Word.member_scale m.ind ha) ha,fun h a _ => h a⟩

theorem member_graph (k : Constants Γ) (hp : WNum Γ p) (ha : WordGraph Γ a) :
    Pred Γ (fun m x => (m.R.stream m.ind).member (p m x) (a m x)) := by
  refine Pred.congr (p := fun m x => ∃ b : m.R.Word, m.M.le b.scale (p m x).scale ∧
    a m x = b ∧ (m.R.stream m.ind).member (p m x) b) ?_ ?_
  · apply Pred.exWord k hp.scale
    intro Δ ρ e b hb
    exact (ha.test e hb).and ((hp.lift e).member hb (k.lift e))
  · intro m x
    exact ⟨fun ⟨_,_,he,h⟩ => he.symm ▸ h,fun h => ⟨_,Word.member_scale m.ind h,rfl,h⟩⟩

variable {f : Transform Γ}

theorem covers_def (h : Within Γ L n) (hf : LiftDef Γ f)
    (hp : WNum Γ p) (hr : WNum Γ r) (hq : WNum Γ q) :
    Pred Γ (fun m x => Covers (L m) (f m x) (p m x) (r m x) (q m x)) := by
  unfold Covers
  refine Pred.and ?_ ?_
  · apply allMembers h.k hr
    intro Δ ρ e a ha
    exact member_graph (h.k.lift e) (hq.lift e) (hf e ha)
  · apply allMembers h.k hp
    intro Δ ρ e a ha
    apply allMembers (h.k.lift e) (hp.lift e)
    intro Θ σ g b hb
    have j := e.comp g
    have k := h.k.lift j
    have tag := (h.impTag.lift j).graph
    have u := WordGraph.cat k tag (WordGraph.cat k (ha.lift g).graph hb.graph)
    have v := WordGraph.cat k tag (WordGraph.cat k (hf j (ha.lift g)) (hf j hb))
    exact (member_graph k (hr.lift j) u).imp (member_graph k (hq.lift j) v)

theorem limit_def (k : Constants Γ) (hs : WNum Γ s) (hr : WNum Γ r)
    (hn : Num Γ n) (C : Nat) :
    Pred Γ (fun m x => limit C (s m x) (r m x) = n m x) := by
  refine Pred.congr (p := fun m x => ∃ u, m.M.le u (n m x) ∧
    power m (r m x).scale C = u ∧ m.R.mulFn (s m x).scale u = n m x) ?_ ?_
  · apply Pred.bex hn
    intro Δ ρ e u hu
    exact (hu.scanPower (hr.lift e) (k.lift e) C).and ((hs.scale.lift e).mul hu (hn.lift e))
  · intro m x
    constructor
    · rintro ⟨_,_,rfl,h⟩
      exact h
    · intro he
      exact ⟨_,he ▸ m.R.le_mul_of_pos_left _ ((m.R.pos_iff _).mpr (s m x).scale_ne),rfl,he⟩

theorem stage_def (h : Within Γ L n) (hf : LiftDef Γ f)
    (hp : WNum Γ p) (hs : WNum Γ s) (hn : Num Γ n) (C : Nat) (hr : WNum Γ r) :
    Pred Γ (fun m x => Stage (L m) (f m x) C (p m x) (s m x) (n m x) (r m x)) := by
  unfold Stage
  refine (pref_def h.k hr hp).imp ((hr.breakAt h.k).imp ?_)
  refine Pred.congr (p := fun m x => ∃ u, m.M.le u (n m x) ∧
    limit C (s m x) (r m x) = u ∧ ∃ z : m.R.Word, m.M.le z.scale (n m x) ∧
    Pref (s m x) z ∧
    (m.R.stream m.ind).good ((m.R.stream m.ind).ok (UniformB.cap m (L m) (n m x))) z ∧
    Covers (L m) (f m x) (p m x) (r m x) z ∧ m.M.le z.scale u) ?_ ?_
  · apply Pred.bex hn
    intro Δ ρ e u hu
    refine (limit_def (h.k.lift e) (hs.lift e) (hr.lift e) hu C).and ?_
    apply Pred.exWord (h.k.lift e) (hn.lift e)
    intro Θ σ g z hz
    have j := e.comp g
    have fl : LiftDef Θ (fun m x => f m (ρ m (σ m x))) := by
      intro Ω τ i a ha
      exact hf (j.comp i) ha
    exact (pref_def (h.k.lift j) (hs.lift j) hz).and
      (((h.lift j).good hz).and ((covers_def (h.lift j) fl (hp.lift j) (hr.lift j) hz).and
        (hz.scale.le (hu.lift g))))
  · intro m x
    constructor
    · rintro ⟨_,hu,rfl,z,hz,hs,hg,hw⟩
      exact ⟨hu,z,hz,hs,(good_cap m _ hz).mp hg,hw⟩
    · rintro ⟨hu,z,hz,hs,hg,hw⟩
      exact ⟨_,hu,rfl,z,hz,hs,(good_cap m _ hz).mpr hg,hw⟩

end SIT.WordReplay
