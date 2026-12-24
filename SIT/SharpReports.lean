import SIT.SharpUReader
import SIT.SharpCensusBase

/-!
# Uniform bounded validation of compressed prefix counts

The validity check quantifies over a pair of adjacent indices. At index
s each possible counter value is bounded by s, even on malformed tapes.
-/
namespace SIT.Sharp.Census
open FragBuss Blocks
variable {F : Kind}

private def Valid (m : World) (n : m.D) (P : m.D → Prop) (C : m.D → m.D → Prop) :=
  C m.O.zero m.O.zero ∧
    ∀ s, m.O.le s n →
      (∃ c, m.O.le c s ∧ C s c) ∧
      (∀ c, m.O.le c s → ∀ d, m.O.le d s → C s c → C s d → c = d) ∧
      (¬ m.O.le n s → ∀ c, m.O.le c s → ∀ d, m.O.le d (m.O.succ s) →
        C s c → C (m.O.succ s) d →
          (P s ∧ d = m.O.succ c) ∨ (¬ P s ∧ d = c))

private theorem valid_iff (m : World) (n : m.D) (P : m.D → Prop) (C : m.D → m.D → Prop)
    (cap : ∀ s c, C s c → m.O.le c s) : Valid m n P C ↔ PrefixLaw m.O n P C := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨fun s hs => ?_,fun {s c d} hs a b => ?_,fun {s c} _ => cap s c,z,
      fun {s c d} hs a b => ?_⟩
    · obtain ⟨c,_,hc⟩ := (h s hs).1
      exact ⟨c,hc⟩
    · exact (h s hs).2.1 c (cap _ _ a) d (cap _ _ b) a b
    · exact (h s ((m.h.discrete.total _ _).resolve_right hs)).2.2 hs c
        (cap _ _ a) d (cap _ _ b) a b
  · intro h
    refine ⟨h.zero,fun s hs => ⟨?_,fun _ _ _ _ => h.unique hs,fun l _ _ _ _ => h.step l⟩⟩
    obtain ⟨c,hc⟩ := h.total _ hs
    exact ⟨c,cap _ _ hc,hc⟩

namespace Validation
open Uniform
variable {Γ : Ctx} {x n z c b r t w i : Fn Γ}

theorem stamped (h : Test F) (hx : Uniform.Num Γ x) (hz : Uniform.Num Γ z)
    (hb : Uniform.Num Γ b) (hr : Uniform.Num Γ r) (ht : Uniform.Num Γ t) (hw : Uniform.Num Γ w)
    (hi : Uniform.Num Γ i) (hc : Uniform.Num Γ c) :
    Uniform.Pred Γ (fun m y => Stamped m F (x m y) (z m y) (b m y) (r m y) (t m y) (w m y)
      (i m y) (c m y)) :=
  (hc.le hi).and (reader hz hb hr ht hw hx hi hc h.uniform)

theorem law (h : Test F) (hx : Uniform.Num Γ x) (hn : Uniform.Num Γ n) (hz : Uniform.Num Γ z)
    (hb : Uniform.Num Γ b) (hr : Uniform.Num Γ r) (ht : Uniform.Num Γ t) (hw : Uniform.Num Γ w) :
    Uniform.Pred Γ (fun m y => PrefixLaw m.O (n m y) (F m (x m y))
      (Stamped m F (x m y) (z m y) (b m y) (r m y) (t m y) (w m y))) := by
  refine Uniform.Pred.congr (P := fun m y => Valid m (n m y) (F m (x m y))
    (Stamped m F (x m y) (z m y) (b m y) (r m y) (t m y) (w m y))) ?_
    (fun m _ => valid_iff m _ _ _ (fun _ _ u => u.1))
  have get {Δ : Ctx} {s : Proj Δ Γ} (e : Ext Δ Γ s) {i c : Fn Δ}
      (hi : Uniform.Num Δ i) (hc : Uniform.Num Δ c) :=
    stamped h (hx.lift e) (hz.lift e) (hb.lift e) (hr.lift e)
      (ht.lift e) (hw.lift e) hi hc
  unfold Valid
  apply (stamped h hx hz hb hr ht hw (Uniform.Num.zero Γ) (Uniform.Num.zero Γ)).and
  apply hn.each
  intro Δ p e s hs
  apply Uniform.Pred.and
  · apply hs.bind
    intro Θ q f c hc
    exact get (e.comp f) (hs.lift f) hc
  apply Uniform.Pred.and
  · apply hs.each
    intro Θ q f c hc
    apply (hs.lift f).each
    intro Ξ u g d hd
    have ef := (e.comp f).comp g
    have hi := hs.lift (f.comp g)
    exact (get ef hi (hc.lift g)).imp ((get ef hi hd).imp ((hc.lift g).eq hd))
  apply ((hn.lift e).le hs).neg.imp
  apply hs.each
  intro Θ q f c hc
  apply (hs.succ.lift f).each
  intro Ξ u g d hd
  have ef := (e.comp f).comp g
  have hi := hs.lift (f.comp g)
  have a := h.uniform (hx.lift ef) hi
  exact (get ef hi (hc.lift g)).imp ((get ef hi.succ hd).imp
    ((a.and (hd.eq (hc.lift g).succ)).or (a.neg.and (hd.eq (hc.lift g)))))

end Validation

theorem Test.reports (h : Test F) {Γ : Uniform.Ctx} {x n z c : Uniform.Fn Γ}
    (hx : Uniform.Num Γ x) (hn : Uniform.Num Γ n) (hz : Uniform.Num Γ z)
    (hc : Uniform.Num Γ c) :
    Uniform.Pred Γ (fun m y => Reports m F (x m y) (n m y) (z m y) (c m y)) := by
  unfold Reports
  apply hz.len.bind
  intro Δ s e b hb
  apply (hz.len.lift e).bind
  intro Θ u f r hr
  have ef := e.comp f
  apply (hz.len.lift ef).bind
  intro Ξ v g t ht
  have efg := ef.comp g
  have lim : Uniform.Num Γ (fun m y => limit m.h (z m y)) :=
    (hz.radd (Uniform.Num.emb _ 2)).power _
  apply (lim.lift efg).bind
  intro Ω p k w hw
  have j := efg.comp k
  have b' := hb.lift ((f.comp g).comp k)
  have r' := hr.lift (g.comp k)
  have t' := ht.lift k
  exact (Validation.law h (hx.lift j) (hn.lift j) (hz.lift j) b' r' t' hw).and
    (Validation.stamped h (hx.lift j) (hz.lift j) b' r' t' hw (hn.lift j) (hc.lift j))

end SIT.Sharp.Census
