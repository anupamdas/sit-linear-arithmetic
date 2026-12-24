import SIT.LocalNum
import SIT.LocalPred

/-!
# Bounded quantification over words in a single model

The constants and the two components of each word are supplied by names
in the local context. Divisors, quotients, and residue witnesses are all
bounded by existing names. This keeps all tested formulas bounded even
in the language without function terms.
-/

namespace SIT.Local

open Semantics Form

variable {m : Param.Model}

/-- Parameters used by the definition of radix words and the separator. -/
structure Constants (Γ : Ctx m) : Prop where
  zero : Num Γ (fun _ => m.R.emb 0)
  one : Num Γ (fun _ => m.R.emb 1)
  two : Num Γ (fun _ => m.R.emb 2)
  fifteen : Num Γ (fun _ => m.R.emb 15)
  sixteen : Num Γ (fun _ => m.R.emb 16)
  thirteen : Num Γ (fun _ => m.R.emb 13)

abbrev WFun (Γ : Ctx m) := Γ.X → m.R.Word

structure WNum (Γ : Ctx m) (f : WFun Γ) : Prop where
  scale : Num Γ (fun x => (f x).scale)
  raw : Num Γ (fun x => (f x).raw)

variable {Γ Δ : Ctx m} {r : Δ.X → Γ.X} {a b n : Γ.X → m.D} {f g : WFun Γ}

theorem Constants.lift (k : Constants Γ) (e : Ext Δ Γ r) : Constants Δ :=
  ⟨k.zero.lift e, k.one.lift e, k.two.lift e, k.fifteen.lift e,
    k.sixteen.lift e, k.thirteen.lift e⟩

theorem WNum.lift (h : WNum Γ f) (e : Ext Δ Γ r) : WNum Δ (fun x => f (r x)) :=
  ⟨h.scale.lift e, h.raw.lift e⟩

theorem Constants.empty (k : Constants Γ) :
    WNum Γ (fun _ => (m.R.stream m.ind).empty) :=
  ⟨k.one, k.zero⟩

theorem Constants.sep (k : Constants Γ) :
    WNum Γ (fun _ => (m.R.stream m.ind).sep) :=
  ⟨k.sixteen, k.thirteen⟩

private theorem dvd_iff (s t : m.D) :
    m.R.Dvd s t ↔ ∃ u, m.M.le u t ∧ m.R.mulFn s u = t := by
  constructor
  · rintro ⟨q, he⟩
    by_cases ht : t = m.R.emb 0
    · rw [ht]
      exact ⟨_, m.R.refl _, m.R.mul_zero _⟩
    exact ⟨q, m.R.dvd_le ⟨s, (m.R.mul_comm q s).trans he⟩ ht, he⟩
  · rintro ⟨q, _, he⟩
    exact ⟨q, he⟩

private theorem pow_iff (s : m.D) :
    m.R.Pow s ↔ s ≠ m.R.emb 0 ∧ ∀ b, m.M.le b s →
      m.R.Dvd b s → b = m.R.emb 1 ∨ m.R.Dvd (m.R.emb 2) b := by
  constructor
  · exact fun h => ⟨h.1, fun b _ => h.2 b⟩
  · exact fun h => ⟨h.1, fun b hb => h.2 b (m.R.dvd_le hb h.1) hb⟩

private theorem radix_iff (s : m.D) :
    m.R.Radix s ↔ m.R.Pow s ∧ ∃ u, m.M.le u s ∧ ∃ v, m.M.le v s ∧
      m.R.mulFn (m.R.emb 15) u = v ∧ m.R.addFn (m.R.emb 1) v = s := by
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨u, hu⟩
    have hv : m.M.le (m.R.mulFn (m.R.emb 15) u) s := by
      rw [hu]
      exact m.R.le_add_left _ _
    have hpos := (m.R.lt_emb 0 15).mpr (by decide)
    exact ⟨u, m.R.trans (m.R.le_mul_of_pos_left u hpos) hv, _, hv, rfl, hu.symm⟩
  · rintro ⟨u, _, v, _, rfl, he⟩
    exact ⟨u, he.symm⟩

private def Ctx.narrow (Γ : Ctx m) (guard : Γ.X → Prop) : Ctx m where
  X := {x : Γ.X // guard x}
  names := Γ.names
  sat σ x := Γ.sat σ x.val
  localize h e := Γ.localize h e

private theorem Ctx.extNarrow (Γ : Ctx m) (guard : Γ.X → Prop) :
    Ext (Γ.narrow guard) Γ (fun x => x.val) :=
  ⟨fun _ h => h, fun h => h⟩

private theorem Pred.within {guard : Γ.X → Prop} (hg : Pred Γ guard)
    {p : ∀ x, guard x → Prop}
    (hp : Pred (Γ.narrow guard) (fun x => p x.val x.property)) :
    Pred Γ (fun x => ∃ h : guard x, p x h) := by
  obtain ⟨A, ab, av, af, ac⟩ := hg
  obtain ⟨B, bb, bv, bf, bc⟩ := hp
  refine ⟨conj A B, ?_, ?_, fun i hi => ⟨af _ hi, bf _ hi⟩, ?_⟩
  · simp [conj, bounded, ab, bb]
  · simp [conj, vars, av, bv]
  intro σ x hx
  rw [Str.sat_conj, ac σ x hx]
  constructor
  · exact fun h => ⟨h.1, (bc σ ⟨x, h.1⟩ hx).mp h.2⟩
  · rintro ⟨e,h⟩
    exact ⟨e, (bc σ ⟨x,e⟩ hx).mpr h⟩

theorem WNum.eq (h : WNum Γ f) (k : WNum Γ g) :
    Pred Γ (fun x => f x = g x) :=
  ((h.scale.eq k.scale).and (h.raw.eq k.raw)).congr (fun _ =>
    ⟨fun he => RingOps.Word.ext he.1 he.2, fun he =>
      ⟨congrArg RingOps.Word.scale he, congrArg RingOps.Word.raw he⟩⟩)

theorem Num.dvd (ha : Num Γ a) (hb : Num Γ b) :
    Pred Γ (fun x => m.R.Dvd (a x) (b x)) := by
  simp only [dvd_iff]
  apply Pred.bex hb
  intro Δ r e u hu
  exact (ha.lift e).mul hu (hb.lift e)

theorem Num.pow (ha : Num Γ a) (k : Constants Γ) :
    Pred Γ (fun x => m.R.Pow (a x)) := by
  simp only [pow_iff]
  refine (ha.ne k.zero).and ?_
  apply Pred.ball ha
  intro Δ r e u hu
  exact (hu.dvd (ha.lift e)).imp ((hu.eq (k.one.lift e)).or ((k.two.lift e).dvd hu))

theorem Num.radix (ha : Num Γ a) (k : Constants Γ) :
    Pred Γ (fun x => m.R.Radix (a x)) := by
  simp only [radix_iff]
  refine (ha.pow k).and ?_
  apply Pred.bex ha
  intro Δ r e u hu
  apply Pred.bex (ha.lift e)
  intro Θ s d v hv
  have ed := e.comp d
  exact ((k.fifteen.lift ed).mul (hu.lift d) hv).and ((k.one.lift ed).add hv (ha.lift ed))

theorem Pred.exWord (k : Constants Γ) (hn : Num Γ n) {p : Γ.X → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx m} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {a : WFun Δ}, WNum Δ a → Pred Δ (fun x => p (r x) (a x))) :
    Pred Γ (fun x => ∃ w : m.R.Word, m.M.le w.scale (n x) ∧ p x w) := by
  have hw : Pred Γ (fun x => ∃ s, m.M.le s (n x) ∧ ∃ v, m.M.le v s ∧
      ∃ h : m.R.Radix s ∧ m.R.LT v s, p x ⟨s, v, h.1, h.2⟩) := by
    apply Pred.bex hn
    intro Θ r e a ha
    apply Pred.bex ha
    intro Δ u d b hb
    have hs := ha.lift d
    have guard := (hs.radix (k.lift (e.comp d))).and (hb.lt hs)
    apply Pred.within guard
    have j := Δ.extNarrow (fun x => m.R.Radix (a (u x)) ∧ m.R.LT (b x) (a (u x)))
    exact hp ((e.comp d).comp j) ⟨hs.lift j, hb.lift j⟩
  apply hw.congr
  intro x
  constructor
  · rintro ⟨s, hs, v, _, h, t⟩
    exact ⟨⟨s, v, h.1, h.2⟩, hs, t⟩
  · rintro ⟨w, hw, t⟩
    exact ⟨w.scale, hw, w.raw, m.R.le_of_lt w.small, ⟨w.radix, w.small⟩, t⟩

end SIT.Local
