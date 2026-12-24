import SIT.Def
import SIT.FiniteSets

/-!
# Eliminating a finite-use predicate parameter

An arbitrary tuple of four model elements determines an actual predicate
on the standard natural numbers by evaluating the membership test at
standard indices. Conversely every finite restriction of a predicate is
realized by a tuple from the standard initial segment.
-/

namespace SIT.Rep

open Semantics Form

variable {Γ Δ : Ctx}

/-- Membership in a family is definable after any context extension
    and at every definable argument. -/
def Family (Γ : Ctx) (P : Γ.X → Nat → Prop) : Prop :=
  ∀ {Δ : Ctx} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : Δ.X → Nat},
    Num Δ a → Pred Δ (fun x => P (r x) (a x))

theorem Family.lift {P : Γ.X → Nat → Prop} {r : Δ.X → Γ.X}
    (hp : Family Γ P) (h : Ext Δ Γ r) : Family Δ (fun x => P (r x)) := by
  intro Θ g k a ha
  exact hp (h.comp k) ha

namespace SetParam

variable {D : Type} {M : Str D}

/-- The table parameters may be nonstandard. Only the index is embedded. -/
private def read (s : Standard M) (σ : Val D) (k i : Nat) : Prop :=
  M.sat (FiniteSets.args (σ k) (σ (k+1)) (σ (k+2)) (σ (k+3)) (s.emb i))
    FiniteSets.formula.compile

private def extend (Γ : Ctx) (k : Nat) : Ctx where
  X := Γ.X × (Nat → Prop)
  names := k :: (k+1) :: (k+2) :: (k+3) :: Γ.names
  sat s σ x := Γ.sat s σ x.1 ∧ ∀ i, x.2 i ↔ read s σ k i
  localize := by
    intro D M s σ τ x hx agree
    refine ⟨Γ.localize hx.1 (fun i hi => agree i (by simp [hi])), ?_⟩
    intro i
    unfold read
    rw [agree k (by simp), agree (k+1) (by simp), agree (k+2) (by simp),
      agree (k+3) (by simp)]
    exact hx.2 i

private theorem extension (Γ : Ctx) (k : Nat) :
    Ext (extend Γ k) Γ Prod.fst :=
  ⟨fun i hi => by simp [extend,hi], fun h => h.1⟩

/-- In the extended context use one fresh variable to evaluate the
    numerical argument, then apply the five-variable membership test. -/
private theorem family (Γ : Ctx) (k : Nat) :
    Family (extend Γ k) Prod.snd := by
  intro Δ r ext a ha
  let i := DSL.spare Δ.names
  have hi : i ∉ Δ.names := DSL.spare_not_mem _
  obtain ⟨f,w,v,t⟩ := ha i hi
  have m₀ := ext.sub k (by simp [extend])
  have m₁ := ext.sub (k+1) (by simp [extend])
  have m₂ := ext.sub (k+2) (by simp [extend])
  have m₃ := ext.sub (k+3) (by simp [extend])
  refine ⟨ex i (conj f (FiniteSets.test k (k+1) (k+2) (k+3) i)),
    ⟨w, FiniteSets.test_wf ..⟩, ?_, ?_⟩
  · intro j hj
    by_cases e : j = i
    · exact Or.inl e
    · refine Or.inr ⟨v _ (by simp [e,hj]), FiniteSets.test_fresh ?_⟩
      intro hm
      simp at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> contradiction
  · intro D M s σ x hx
    have updated (d : D) : Δ.sat s (set σ i d) x :=
      Δ.localize hx (fun j hj => set_other (fun e : j = i => hi (e ▸ hj)) σ d)
    have atIndex (d : D) (hd : d = s.emb (a x)) :
        M.sat (set σ i d) (FiniteSets.test k (k+1) (k+2) (k+3) i) ↔
          (r x).2 (a x) := by
      subst d
      rw [FiniteSets.test_sat, set_self]
      exact ((ext.map (updated (s.emb (a x)))).2 (a x)).symm
    rw [Str.sat_ex]
    constructor
    · rintro ⟨d, hd⟩
      rw [Str.sat_conj, t s _ x (updated d), set_self] at hd
      exact (atIndex d hd.1).mp hd.2
    · intro h
      refine ⟨s.emb (a x), ?_⟩
      rw [Str.sat_conj, t s _ x (updated _), set_self]
      exact ⟨rfl, (atIndex _ rfl).mpr h⟩


private def put (σ : Val D) (k : Nat) (h e a b : D) : Val D :=
  set (set (set (set σ k h) (k+1) e) (k+2) a) (k+3) b

private theorem put_agrees (σ : Val D) (k j : Nat) (h e a b : D) (hj : j < k) :
    put σ k h e a b j = σ j := by
  simp (disch := omega) only [put, set_other]

private theorem read_standard (s : Standard M) (σ : Val D)
    (k h e a b i : Nat) :
    read s (put σ k (s.emb h) (s.emb e) (s.emb a) (s.emb b)) k i ↔
      FiniteSets.Elem h e a b i := by
  simp (disch := omega) only [read, put, set_self, set_other]
  exact FiniteSets.correct s h e a b i

end SetParam
open SetParam

/-- Existential quantification of a predicate parameter that is observed
    only on a finite initial segment. The cutoff N itself need not be
    represented by a formula. -/
theorem Pred.setEx {N : Γ.X → Nat} {p : Γ.X → (Nat → Prop) → Prop}
    (hlocal : ∀ x (P Q : Nat → Prop),
      (∀ i ≤ N x, P i ↔ Q i) → (p x P ↔ p x Q))
    (h : ∀ {Δ : Ctx} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {P : Δ.X → Nat → Prop}, Family Δ P → Pred Δ (fun x => p (r x) (P x))) :
    Pred Γ (fun x => ∃ P, p x P) := by
  let k := DSL.spare Γ.names
  obtain ⟨f,w,v,t⟩ := h (extension Γ k) (family Γ k)
  refine ⟨ex k (ex (k+1) (ex (k+2) (ex (k+3) f))), w, ?_, ?_⟩
  · intro j hj
    by_cases h₀ : j = k
    · exact Or.inl h₀
    apply Or.inr
    by_cases h₁ : j = k+1
    · exact Or.inl h₁
    apply Or.inr
    by_cases h₂ : j = k+2
    · exact Or.inl h₂
    apply Or.inr
    by_cases h₃ : j = k+3
    · exact Or.inl h₃
    exact Or.inr (v j (by simp [extend, hj, h₀, h₁, h₂, h₃]))
  · intro D M s σ x hx
    have witness (u e a b : D) :
        M.sat (put σ k u e a b) f ↔ p x (read s (put σ k u e a b) k) := by
      apply t s _ (x, read s (put σ k u e a b) k)
      refine ⟨Γ.localize hx ?_, fun _ => Iff.rfl⟩
      exact fun j hj => put_agrees σ k j u e a b (DSL.lt_spare hj)
    simp only [Str.sat_ex]
    constructor
    · rintro ⟨u,e,a,b,hf⟩
      exact ⟨_, (witness u e a b).mp hf⟩
    · rintro ⟨P,hp⟩
      obtain ⟨u,e,a,b,he⟩ := FiniteSets.encode (N x) P
      refine ⟨s.emb u, s.emb e, s.emb a, s.emb b, (witness _ _ _ _).mpr ?_⟩
      apply (hlocal x P _ ?_).mp hp
      exact fun i hi => (he i hi).symm.trans (read_standard s σ k u e a b i).symm

end SIT.Rep
