import SIT.FragAxiomGuard
import SIT.FragAxiomNodes

/-!
# Availability of every premise in a displayed template

The induction here is on the standard template. The environment and
stored descriptions remain arbitrary words of a positive model.
-/
namespace SIT.FragAxiom.Term
open Form Semantics FragPositive FragNode FragNode.Names Words
open FragName.Templates (wrap apartLine nameLiteral Separation)
open FragModal.Model (print)
open FragModal.Replay (Available stream)
open FragNodeEquation (available1 available2 available3)
open FragScan.Grammar (tallies)
open FragBuss
noncomputable section
variable {i : Nat} {hi : 1 ≤ i}

private theorem increase {D : Type} {R : Ops D} {H : R.Models i}
    {q a x : H.ring.Word} {J E : Nat}
    (h : Available (m := bundle H hi) (hp hi) (table H hi) J q a x) (e : J ≤ E) :
    Available (m := bundle H hi) (hp hi) (table H hi) E q a x :=
  fun _ p g => (h _ p g).raise e

theorem root_in (r : Term) : r ∈ r.subs := by
  cases r <;> simp [subs]

theorem ready {W : List Nat} {V : Nat} (vc : Typed hi W V) (hw : 0 ∉ W)
    (r : Term) (hv : r.valid) (C : Nat) :
    ∃ J, ∀ {D : Type} {R : Ops D} {H : R.Models i} {k : Nat} {n : D}
      {p t q a : H.ring.Word} (h : Pass.Full W k (m := words H hi) n p t)
      {ρ f : Env (concrete H hi)}, Pass.certified (m := words H hi) i t q →
      (∀ j, tallies.form (words H hi) (f j)) →
      (∀ j, R.le (f j).scale (FragModal.power H.ring
        (FragModal.Replay.weight (bundle H hi) a) (C+1))) →
      r.checks ρ → (∀ j ∈ r.subs, Known h ρ f j ∧
        R.le (j.eval ρ).scale (FragModal.Replay.weight (bundle H hi) a)) →
      ∀ B ∈ r.ps i, Available (m := bundle H hi) (hp hi) (table H hi) J q a
        (print (m := bundle H hi) (hp hi) f (B.subst (pass W 0))) := by
  induction r with
  | name j =>
    refine ⟨V,?_⟩
    intro X R H k n p t q a h ρ f _ _ _ _ hs B hb
    obtain ⟨known,le⟩ := hs _ (root_in _)
    rw [ps,List.mem_singleton] at hb
    subst B
    exact typed vc known.1 le (Nat.le_refl _)
  | lit j =>
    obtain ⟨D,r⟩ := literal_rate hi hw j
    refine ⟨D,?_⟩
    intro X R H k n p t q a h ρ f _ _ _ _ hs B hb
    obtain ⟨known,le⟩ := hs _ (root_in _)
    rw [ps,List.mem_singleton] at hb
    subst B
    exact r known.1 le (Nat.le_refl _)
  | arg j =>
    refine ⟨0,?_⟩
    intro X R H k n p t q a h ρ f ct _ _ _ hs B hb
    have known := (hs _ (root_in _)).1
    rw [ps,List.mem_singleton] at hb
    subst B
    exact earlier ct (v := ρ (.arg j)) known.1 (by simp [Pass.requests]) trivial
  | matrix =>
    refine ⟨0,?_⟩
    intro X R H k n p t q a h ρ f ct _ _ hc hs B hb
    have known := (hs _ (root_in _)).1
    rw [ps,List.mem_singleton] at hb
    subst B
    exact earlier ct (v := ρ .matrix) known.1 (by simp [Pass.requests]) hc
  | one d x ih =>
    have g := hv
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨D,r⟩ := available1 (hp hi) W d (by rw [g.1.2]; rfl) (.one d x) x C
    obtain ⟨E,u⟩ := ih g.2
    refine ⟨D+E,?_⟩
    intro X R H k n p t q a h ρ f cert hf hl hc hs
    simp only [subs,List.forall_mem_cons] at hs
    simp only [ps,List.forall_mem_cons]
    have e := get1 hv hs.1.1 (hs.2 _ (root_in _)).1
    exact ⟨increase (r (FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi)) hf (fun j => (hf j).1.1.clean) hl e) (by omega),fun _ hb =>
      increase (u h cert hf hl hc hs.2 _ hb) (by omega)⟩
  | two d x y ix iy =>
    have g := hv
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨D,r⟩ := available2 (hp hi) W d (by rw [g.1.1.2]; rfl) (.two d x y) x y C
    obtain ⟨E,u⟩ := ix g.1.2
    obtain ⟨G,v⟩ := iy g.2
    refine ⟨D+E+G,?_⟩
    intro X R H k n p t q a h ρ f cert hf hl hc hs
    simp only [subs,List.forall_mem_cons,List.forall_mem_append] at hs
    simp only [ps,List.forall_mem_cons,List.forall_mem_append]
    have e := get2 hv hs.1.1 (hs.2.1 _ (root_in _)).1 (hs.2.2 _ (root_in _)).1
    exact ⟨increase (r (FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi)) hf (fun j => (hf j).1.1.clean) hl e) (by omega),
      fun _ hb => increase (u h cert hf hl hc.1 hs.2.1 _ hb) (by omega),
      fun _ hb => increase (v h cert hf hl hc.2 hs.2.2 _ hb) (by omega)⟩
  | three d x y z ix iy iz =>
    have g := hv
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨D,r⟩ := available3 (hp hi) W d (by rw [g.1.1.1.2]; rfl) (.three d x y z) x y z C
    obtain ⟨E,u⟩ := ix g.1.1.2
    obtain ⟨G,v⟩ := iy g.1.2
    obtain ⟨J,w⟩ := iz g.2
    refine ⟨D+E+G+J,?_⟩
    intro X R H k n p t q a h ρ f cert hf hl hc hs
    simp only [subs,List.forall_mem_cons,List.forall_mem_append] at hs
    simp only [ps,List.forall_mem_cons,List.forall_mem_append]
    have e := get3 hv hs.1.1 (hs.2.1.1 _ (root_in _)).1 (hs.2.1.2 _ (root_in _)).1
      (hs.2.2 _ (root_in _)).1
    exact ⟨increase (r (FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi)) hf (fun j => (hf j).1.1.clean) hl e) (by omega),
      ⟨fun _ hb => increase (u h cert hf hl hc.1 hs.2.1.1 _ hb) (by omega),
       fun _ hb => increase (v h cert hf hl hc.2.1 hs.2.1.2 _ hb) (by omega)⟩,
      fun _ hb => increase (w h cert hf hl hc.2.2 hs.2.2 _ hb) (by omega)⟩

end
end SIT.FragAxiom.Term
