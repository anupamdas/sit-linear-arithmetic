import SIT.SharpChronological
import SIT.SharpOrdinary

/-!
# From chronological blocks to the polynomial replay sentence

The local hypotheses concern ordinary words of an arbitrary zero-level
model. Only the constant token budget is chosen independently of the
model and input. Conversion to bit length uses the actual sentinel code.
-/
namespace SIT.Sharp.Chronological
open Semantics FragDef Grammar Words FragBuss
variable {m : World} {k : Nat} {q p a b : m.R.Word}

/-- Local proof blocks in a sharp environment. Output and input
counting tapes can be attached later, independently of the blocks. -/
def Plan (p a b : m.R.Word) (k : Nat) :=
  ∃ (Γ : Ctx m.D) (σ : Val m.D) (x : Γ.X), Γ.sat σ x ∧
    ∃ (f : Map m) (out t : m.R.Word) (loc : m.R.Word → m.R.Word → Prop)
      (mid : m.R.Word → m.R.Word → m.R.Word → Prop),
      Reads m Γ (fun _ => p) (fun _ => f) ∧ Located m Γ (fun _ => loc) ∧
      Blocks p out f loc mid ∧ Checkpoint out (loc m.stream.empty) ∧
      tallies.form m b ∧ m.stream.accept (L m) t (arrow (f a) b) ∧
      m.O.le (m.O.succ (m.O.add (m.O.add (m.h.size out) (m.h.size t)) (m.h.size b)))
        (m.O.mul (m.R.emb k) (m.O.len p.code))

theorem code_bound (h : m.O.le (m.h.size q) (m.O.mul (m.R.emb k) (m.O.len p.code))) :
    m.O.le (m.O.len q.code) (m.O.mul (m.R.emb (4*k+1)) (m.O.len p.code)) := by
  let d := m.h.discrete
  have positive : m.O.le m.O.one (m.O.len p.code) := by
    change m.M.le m.O.one (m.h.lenOps.len p.code)
    rw [(size_jump p).code_len p,m.h.add_eq,m.h.emb_one,d.add_comm]
    exact le_add m.h _ _
  change m.M.le (m.h.lenOps.len q.code) _
  have eq : m.R.emb (4*k+1) = m.O.succ (m.R.emb (4*k)) := by
    rw [← m.R.add_emb,m.h.add_eq,m.h.emb_one]
    rfl
  rw [(size_jump q).code_len q,m.h.add_eq,m.h.emb_one,m.h.mul_eq,d.mul_comm,
    eq,succ_mul m.h,← m.R.mul_emb,m.h.mul_eq,d.mul_assoc]
  exact d.trans (add_r m.h (mul_l m.h _ h) _) (add_l m.h _ positive)

theorem Plan.run (h : Plan p a b k) (input : m.stream.accept (L m) p a) :
    ∃ q : m.R.Word, m.O.le (m.O.len q.code) (m.O.mul (m.R.emb (4*k+1)) (m.O.len p.code)) ∧
      m.stream.accept (L m) q b := by
  obtain ⟨Γ,σ,x,hx,f,out,t,loc,mid,readable,cut,blocks,start,form,tail,budget⟩ := h
  apply Counted.withWord (m := m) hx p
  intro Δ r e τ y hy hp
  apply Counted.withWord (m := m) hy out
  intro Θ s g ν z hz ho
  have lc : Located m Θ (fun _ => loc) := fun {_ _} k => cut ((e.comp g).comp k)
  obtain ⟨q,pref,proof⟩ := replay (f := fun _ => f) (atCut := fun _ => loc) (mid := mid) hz (hp.lift g) ho (readable.lift (e.comp g))
    lc input blocks start form tail
  exact ⟨_,code_bound (m.h.discrete.trans (replay_bound pref) budget),proof⟩

def Plans (A : Fm) (rate : Nat) :=
  ∀ (m : World) (p : m.R.Word), m.stream.accept (L m) p (m.R.word (word A)) →
    Plan p (m.R.word (word A)) (m.R.word (word (Ordinary.boxed A))) rate

theorem linear {A : Fm} (h : Plans A k) : Ordinary.Linear A (4*k + 1) :=
  fun m p hp => (h m p hp).run hp

theorem polynomial {A : Fm} (h : Plans A k) :
    T0.Proves (UniformB.replaySentence Ordinary.checker A (2*(4*k+1))) :=
  Ordinary.polynomial_of_linear (linear h)

theorem sit (h : Plans Ordinary.fixed k) : T0.Proves Ordinary.goal :=
  Ordinary.sit_of_linear (linear h)

end SIT.Sharp.Chronological
