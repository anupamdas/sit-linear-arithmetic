import SIT.SharpOrdinary

/-!
# Provability of arbitrary model words for the ordinary level-zero test

The checker is the bounded structural checker. All input codes are
arbitrary, both at the level of the closure laws and under predicates
in the fixed auxiliary derivations.
-/
namespace SIT.Sharp.Ordinary
open FragModal Semantics Form Grammar

theorem complete_aux {P : Type} [Aux.Index P] {A : Form P} (hw : A.WF)
    (sem : ∀ (m : World) (U : P → m.D → Prop) (σ : Val m.D), Aux.sat m.M U σ A) :
    FragCalc.Provable T0.allowed T0.axioms A := by
  refine FragCalc.complete_aux T0.wf hw ?_
  intro D nd M hm ind
  obtain ⟨R,H,e,hl⟩ := World.expands (Model.ofModels M hm ind)
  change R.graphs = M at e
  rw [← e]
  exact sem ⟨_,R,H,hl⟩

def Proves (m : World) (a : m.R.Word) :=
  ∃ p, m.stream.accept (Matcher.labels Syntax.exam m) p a

theorem sat_provAt (m : World) (σ : Val m.D) :
    m.M.sat σ (UniformB.provAt checker) ↔
      ∃ b : m.R.Word, b.code = σ 0 ∧ Proves m b := by
  simp only [UniformB.provAt,Str.sat,Form.eq,Str.atomic,Str.sat_ex,set_self,
    set_other (by decide : 0 ≠ 2),sat_test checker m.M,reads m,
    set_other (by decide : 2 ≠ 3)]
  constructor
  · intro test
    obtain ⟨_,w,b,_,hb,hw⟩ := test _ rfl
    exact ⟨b,hb,w,hw⟩
  · rintro ⟨b,hb,w,hw⟩ _ rfl
    exact ⟨w.code,w,b,rfl,hb,hw⟩

namespace Proves
variable {m : World} {a b v : m.R.Word}

theorem form (ha : Proves m a) : tallies.form m a := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨r,hr⟩ := m.stream.accept_member _ hp
  exact (hp.1.2 r a hr).1

theorem ax (hf : tallies.form m a) (h : (Matcher.labels Syntax.exam m).ax a) : Proves m a :=
  ⟨_,m.stream.accept_ax _ hf hf.1.1.clean h⟩

theorem gen (ha : Proves m a) (hv : v.isName) :
    Proves m (m.R.word [.all] ⋄ v ⋄ a) := by
  have hf := tallies.form_all (m := m) (a := v) (b := a) hv ha.form
  obtain ⟨p,hp⟩ := ha
  exact ⟨_,m.stream.accept_gen _ (v := v) hp hv hf hf.1.1.clean rfl⟩

theorem mp (major : Proves m (m.R.word [.imp] ⋄ a ⋄ b))
    (ha : Proves m a) (hf : tallies.form m b) : Proves m b := by
  obtain ⟨p,hp⟩ := major
  obtain ⟨q,hq⟩ := ha
  exact ⟨_,m.stream.accept_mp _ hp hq hf hf.1.1.clean⟩

end Proves
end SIT.Sharp.Ordinary
