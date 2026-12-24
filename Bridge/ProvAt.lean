import Bridge.AxiomCases
import Bridge.View

/-!
# Provability of arbitrary model words for polynomial-induction proofs

The checker is the bounded structural checker. All input codes are
arbitrary, both at the level of the closure laws and under predicates
in the fixed auxiliary derivations.
-/
namespace SIT.Sharp.Recast.Ordinary
open FragModal Semantics Form Grammar

namespace Proves
variable {m : World} {a b v : m.R.Word}

theorem form (ha : Proves m a) : tallies.form m a := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨r,hr⟩ := m.stream.accept_member _ hp
  exact (hp.1.2 r a hr).1

theorem ax (hf : tallies.form m a) (h : (Recast.labels m).ax a) : Proves m a :=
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
end SIT.Sharp.Recast.Ordinary
