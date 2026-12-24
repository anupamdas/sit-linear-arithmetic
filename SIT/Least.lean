import SIT.Standard

/-!
# Recovering a graph from correct standard certificates

A candidate bound must admit a certificate for the output, and all
certificates inside that bound must agree with the output.  On a
standard input we can compare any proposed bound with a standard
one known to contain a correct certificate.  The argument only uses
correctness of the verifier when its three arguments are standard.
-/

namespace SIT.Least

open Semantics Form

/-- Input 4 and output 2 remain free. The common bound is 5, the
certificate witness is 6, and a competing output is 8. -/
def graph (c : Nat → Nat → Fm) : Fm :=
  ex 5 (conj (atom (.le 2 5))
    (conj (neg (bd 6 5 (neg (c 2 6))))
      (bd 8 5 (bd 6 5 (imp (c 8 6) (Form.eq 8 2))))))

/-- Only the two occurrences actually used in the graph have to meet
the syntactic and semantic requirements. -/
structure Spec (c : Nat → Nat → Fm) (cert : Nat → Nat → Nat → Prop)
    (f : Nat → Nat) : Prop where
  wf : ∀ i j, (i = 2 ∨ i = 8) → j = 6 → (c i j).WF
  fresh : ∀ i j, (i = 2 ∨ i = 8) → j = 6 →
    ∀ k, k ≠ 4 → k ≠ i → k ≠ j → (c i j).Fresh k
  agree : ∀ i j, (i = 2 ∨ i = 8) → j = 6 →
    ∀ {D : Type} {M : Str D} (s : Standard M) (σ : Val D) (n z t : Nat),
      σ 4 = s.emb n → σ i = s.emb z → σ j = s.emb t →
      (M.sat σ (c i j) ↔ cert n z t)
  total : ∀ n, ∃ t, cert n (f n) t
  unique : ∀ n z t, cert n z t → z = f n

variable {c : Nat → Nat → Fm} {cert : Nat → Nat → Nat → Prop} {f : Nat → Nat}

theorem graphWF (h : Spec c cert f) : (graph c).WF := by
  simp [graph, ex, conj, Form.eq, WF, h.wf 2 6 (Or.inl rfl) rfl,
    h.wf 8 6 (Or.inr rfl) rfl]

theorem graphFresh (h : Spec c cert f) (i : Nat) (hi : i ≠ 4) (ho : i ≠ 2) :
    (graph c).Fresh i := by
  by_cases h5 : i = 5
  · simp [graph, ex, Fresh, h5]
  by_cases h6 : i = 6
  · subst i; simp [graph, ex, conj, Form.eq, Fresh, Atom.vars]
  have h2 := h.fresh 2 6 (Or.inl rfl) rfl i hi ho h6
  by_cases h8 : i = 8
  · subst i; simp [graph, ex, conj, Form.eq, Fresh, Atom.vars, h2]
  have h8' := h.fresh 8 6 (Or.inr rfl) rfl i hi h8 h6
  simp [graph, ex, conj, Form.eq, Fresh, Atom.vars, h2, h8', ho, h5, h6, h8]

variable {D : Type} {M : Str D}

private theorem unpack (σ : Val D) :
    M.sat σ (graph c) ↔
      ∃ w, M.le (σ 2) w ∧
        (∃ t, M.le t w ∧ M.sat (set (set σ 5 w) 6 t) (c 2 6)) ∧
        ∀ z, M.le z w → ∀ t, M.le t w →
          M.sat (set (set (set σ 5 w) 8 z) 6 t) (c 8 6) → z = σ 2 := by
  classical
  simp [graph, Str.sat_ex, Str.sat_conj, Str.sat, Str.atomic, Form.eq, Semantics.set]

/-- Every bound is either below the standard comparison bound, making
all its certificates standard, or contains the known standard witness. -/
theorem sat_iff (h : Spec c cert f) (s : Standard M) (σ : Val D)
    (n : Nat) (hn : σ 4 = s.emb n) :
    M.sat σ (graph c) ↔ σ 2 = s.emb (f n) := by
  obtain ⟨t₀, ht₀⟩ := h.total n
  let k := max (f n) t₀
  have hz : M.le (s.emb (f n)) (s.emb k) := (s.le _ _).mpr (Nat.le_max_left _ _)
  have ht : M.le (s.emb t₀) (s.emb k) := (s.le _ _).mpr (Nat.le_max_right _ _)
  have left (w : D) (z t : Nat) (he : σ 2 = s.emb z) :
      M.sat (set (set σ 5 w) 6 (s.emb t)) (c 2 6) ↔ cert n z t :=
    h.agree 2 6 (Or.inl rfl) rfl s _ n z t (by simp [Semantics.set, hn])
      (by simp [Semantics.set, he]) (by simp)
  have right (w : D) (z t : Nat) :
      M.sat (set (set (set σ 5 w) 8 (s.emb z)) 6 (s.emb t)) (c 8 6) ↔ cert n z t :=
    h.agree 8 6 (Or.inr rfl) rfl s _ n z t (by simp [Semantics.set, hn])
      (by simp [Semantics.set]) (by simp)
  rw [unpack]
  constructor
  · rintro ⟨w, hw, ⟨u, hu, hc⟩, hall⟩
    rcases s.totalOrder w (s.emb k) with hlo | hhi
    · obtain ⟨z, _, he⟩ := s.small _ k (s.trans hw hlo)
      obtain ⟨t, _, rfl⟩ := s.small _ k (s.trans hu hlo)
      exact he.trans (congrArg s.emb (h.unique n z t ((left w z t he).mp hc)))
    · exact (hall _ (s.trans hz hhi) _ (s.trans ht hhi) ((right w _ _).mpr ht₀)).symm
  · intro he
    refine ⟨s.emb k, he.symm ▸ hz, ⟨s.emb t₀, ht, (left _ _ _ he).mpr ht₀⟩, ?_⟩
    intro z hz' t ht' hc
    obtain ⟨a, _, rfl⟩ := s.small _ k hz'
    obtain ⟨b, _, rfl⟩ := s.small _ k ht'
    exact (congrArg s.emb (h.unique n a b ((right _ _ _).mp hc))).trans he.symm

end SIT.Least
