import SIT.SharpMatrixLaws
import SIT.SharpWordTests

/-!
# Sharp tests with the three prefix tables as fixed parameters

The count of a slice is obtained by comparing two prefix counts.
Attaching tables extends the context at a fixed valuation, before
any sharp induction. No tape is an existential witness in a sharp test.
-/
namespace SIT.Sharp
open FragDef Semantics Grammar Words
variable {m : World} {Γ Δ : Ctx m.D} {r : Δ.X → Γ.X} {w u v : WFn m.h Γ}
    {ts : List Tok} {σ : Val m.D} {x : Γ.X}

def Summed (m : World) (Γ : Ctx m.D) (w : WFn m.h Γ) (ts : List Tok) :=
  ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {p : WFn m.h Δ},
    WordDef m Δ p → (∀ y, Pref (p y) (w (r y))) → ∀ {c : Fn Δ},
      Num m.O Δ c → Pred m.O Δ (fun y => c y = tallies.tally ts m (p y))

theorem Summed.lift (hw : Summed m Γ w ts) (e : Ext Δ Γ r) :
    Summed m Δ (fun y => w (r y)) ts :=
  fun {_ _} f => hw (e.comp f)

theorem Summed.left (hw : Summed m Γ w ts) (eq : ∀ x, w x = u x ⋄ v x) :
    Summed m Γ u ts := by
  intro Δ r e p hp l c hc
  apply hw e hp _ hc
  intro y
  rw [eq]
  exact (l y).extend _

theorem Summed.right (hw : Summed m Γ w ts) (hu : WordDef m Γ u)
    (eq : ∀ x, w x = u x ⋄ v x) : Summed m Γ v ts := by
  intro Δ r e p hp l c hc
  obtain ⟨z,hz,cap⟩ := hu.cap
  refine Pred.congr (P := fun y => ∃ a, m.O.le a (m.O.len (z (r y))) ∧
    a = tallies.tally ts m (u (r y)) ∧
    m.R.addFn a (c y) = tallies.tally ts m (u (r y) ⋄ p y)) ?_ ?_
  · apply (hz.lift e).sharpEx
    intro Θ s f a ha
    have h := e.comp f
    apply ((hw.left eq) h (hu.lift h) (fun _ => .refl _) ha).and
    apply hw h ((hu.lift h).cat (hp.lift f)) _ (Num.radd m.h ha (hc.lift f))
    intro y
    obtain ⟨q,k⟩ := l (s y)
    rw [eq,k]
    exact ⟨q,(assoc ..).symm⟩
  intro y
  simp only [tallies.cat]
  constructor
  · rintro ⟨_,_,rfl,e⟩
    exact m.R.add_left_cancel e
  · intro h
    obtain ⟨_,_,law,t⟩ := (letters_test ts).law (u (r y)).raw (size_bound (u (r y)))
    exact ⟨_,m.R.trans (law.bound (m.R.refl _) t)
      (m.R.trans (size_bound _) (m.h.len_mono (cap _))),rfl,congrArg (m.R.addFn _) h⟩

theorem Summed.attach (hx : Γ.sat σ x) (ts : List Tok) (a : m.R.Word)
    {Q : Prop}
    (k : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {τ : Val m.D} {y : Δ.X}, Δ.sat τ y → Summed m Δ (fun _ => a) ts → Q) : Q := by
  obtain ⟨C,hc,law,_⟩ := (letters_test ts).law a.raw (size_bound a)
  obtain ⟨Δ,r,y,τ,B,e,hy,_,d,g⟩ := hc hx
  let P := fun u => B u = C
  have sat : (Δ.sub P).sat τ ⟨y,g⟩ := hy
  apply k (e.comp (Δ.subExt P)) sat
  intro Θ f i p hp b c h
  refine (d ((Δ.subExt P).comp i) hp.size h).congr ?_
  intro z
  change B (f z).val (m.h.size (p z)) (c z) ↔ _
  rw [(f z).property]
  generalize he : p z = q
  have pref : Pref q a := he ▸ b z
  have l := (size_le q a).mpr pref.le
  have exactValue (t : m.D) (ht : C (m.h.size q) t) :
      t = tallies.tally ts m q := by
    apply (letters_test ts).eq_at (size_bound q) l hc law ht
    intro j hj
    obtain ⟨v,rfl⟩ := pref
    exact letters_left ts q v hj
  obtain ⟨v,hv⟩ := law.total _ l
  exact ⟨exactValue _,fun eq => (eq.trans (exactValue v hv).symm).symm ▸ hv⟩

structure Counted (m : World) (Γ : Ctx m.D) (w : WFn m.h Γ) : Prop extends WordDef m Γ w where
  plus : Summed m Γ w atLeastTwo
  extra : Summed m Γ w three
  minus : Summed m Γ w leaf

namespace Counted

theorem lift (hw : Counted m Γ w) (e : Ext Δ Γ r) :
    Counted m Δ (fun y => w (r y)) :=
  ⟨hw.toWordDef.lift e,Summed.lift hw.plus e,Summed.lift hw.extra e,Summed.lift hw.minus e⟩

theorem left (hw : Counted m Γ w) (hu : WordDef m Γ u) (eq : ∀ x, w x = u x ⋄ v x) :
    Counted m Γ u := ⟨hu,Summed.left hw.plus eq,Summed.left hw.extra eq,Summed.left hw.minus eq⟩

theorem right (hw : Counted m Γ w) (hu : WordDef m Γ u) (hv : WordDef m Γ v)
    (eq : ∀ x, w x = u x ⋄ v x) :
    Counted m Γ v := ⟨hv,Summed.right hw.plus hu eq,Summed.right hw.extra hu eq,Summed.right hw.minus hu eq⟩

theorem withWord (hx : Γ.sat σ x) (a : m.R.Word) {Q : Prop}
    (k : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {τ : Val m.D} {y : Δ.X}, Δ.sat τ y → Counted m Δ (fun _ => a) → Q) : Q := by
  apply Ctx.withWord (H := m.h) hx a
  intro Δ r e τ y hy ha
  apply Summed.attach hy atLeastTwo a
  intro Θ s f υ z hz h1
  apply Summed.attach hz three a
  intro Ξ t g ν j hj h2
  apply Summed.attach hj leaf a
  intro Ω q i μ l hl h3
  exact k (e.comp (f.comp (g.comp i))) hl
    ⟨WordDef.ofNum (ha.lift (f.comp (g.comp i))),h1.lift (g.comp i),h2.lift i,h3⟩

end Counted
end SIT.Sharp
