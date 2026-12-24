import SIT.Def

/-!
# Closure of represented arithmetic data under operations and comparisons

The two arguments of a binary relation are bound outside the names
used by the context. Locality preserves the interpretation of the
parameters during each such update.
-/

namespace SIT.Rep.Num

open Semantics Form DSL

variable {Γ : Ctx} {a b : Γ.X → Nat}

theorem const (Γ : Ctx) (n : Nat) : Num Γ (fun _ => n) := by
  intro y _
  refine ⟨Numeral.num y n, Numeral.wf y n, ?_, ?_⟩
  · exact fun _ hi => Numeral.fresh n (fun h => hi (List.mem_cons.mpr (.inl h)))
  · exact fun s σ _ _ => s.num_iff σ y n

/-- Bind both values and test the final relation. The names in extra
    are reserved for the relation, for example the output of addition. -/
private theorem binary (ha : Num Γ a) (hb : Num Γ b) (extra : List Nat)
    (R : Nat → Nat → Atom)
    (fr : ∀ u v i, i ≠ u → i ≠ v → i ∉ extra → i ∉ (R u v).vars)
    (P : ∀ {D : Type} {M : Str D}, Standard M → Val D → Γ.X → Prop)
    (test : ∀ {D : Type} {M : Str D} (s : Standard M) (σ : Val D) (x : Γ.X)
      (u v : Nat), u ∉ extra → v ∉ extra → v ≠ u →
      (M.atomic (set (set σ u (s.emb (a x))) v (s.emb (b x))) (R u v) ↔ P s σ x)) :
    ∃ f : Fm, f.WF ∧ (∀ i, i ∉ extra ++ Γ.names → f.Fresh i) ∧
      ∀ {D : Type} {M : Str D} (s : Standard M) (σ : Val D) (x : Γ.X),
        Γ.sat s σ x → (M.sat σ f ↔ P s σ x) := by
  let u := spare (extra ++ Γ.names)
  let v := spare (u :: (extra ++ Γ.names))
  have hu : u ∉ extra ++ Γ.names := spare_not_mem _
  have hv : v ∉ u :: (extra ++ Γ.names) := spare_not_mem _
  simp only [List.mem_cons, List.mem_append, not_or] at hu hv
  obtain ⟨A, aw, af, ac⟩ := ha u hu.2
  obtain ⟨B, bw, bf, bc⟩ := hb v hv.2.2
  refine ⟨ex u (conj A (ex v (conj B (atom (R u v))))), ⟨aw, bw, True.intro⟩, ?_, ?_⟩
  · intro i hi
    simp only [List.mem_append, not_or] at hi
    by_cases h : i = u
    · exact Or.inl h
    refine Or.inr ⟨af i (by simp [h, hi.2]), ?_⟩
    by_cases k : i = v
    · exact Or.inl k
    exact Or.inr ⟨bf i (by simp [k, hi.2]), fr u v i h k hi.1⟩
  · intro D M s σ x hx
    have hs (d : D) : Γ.sat s (set σ u d) x := by
      apply Γ.localize hx
      intro i hi
      exact set_other (fun (e : i = u) => hu.2 (e ▸ hi)) σ d
    have ht (d e : D) : Γ.sat s (set (set σ u d) v e) x := by
      apply Γ.localize (hs d)
      intro i hi
      exact set_other (fun (z : i = v) => hv.2.2 (z ▸ hi)) _ _
    have hA (d : D) : M.sat (set σ u d) A ↔ d = s.emb (a x) := by
      rw [ac s _ x (hs d), set_self]
    have hB (d e : D) :
        M.sat (set (set σ u d) v e) B ↔ e = s.emb (b x) := by
      rw [bc s _ x (ht d e), set_self]
    simp only [Str.sat_ex, Str.sat_conj, hA, hB, exists_eq_left]
    exact test s σ x u v hu.1 hv.2.1 hv.1

theorem add (ha : Num Γ a) (hb : Num Γ b) : Num Γ (fun x => a x + b x) := by
  intro y _
  refine binary ha hb [y] (fun u v => .add u v y) ?_
    (fun s σ x => σ y = s.emb (a x + b x)) ?_
  · intro u v i hi hj hk
    have hy : i ≠ y := by simpa using hk
    simp [Atom.vars, hi, hj, hy]
  · intro D M s σ x u v hu hv hvu
    have hyu : y ≠ u := Ne.symm (by simpa using hu)
    have hyv : y ≠ v := Ne.symm (by simpa using hv)
    simp only [Str.atomic, set_other hyu, set_other hyv, set_other (Ne.symm hvu),
      set_self, s.add]

theorem mul (ha : Num Γ a) (hb : Num Γ b) : Num Γ (fun x => a x * b x) := by
  intro y _
  refine binary ha hb [y] (fun u v => .mul u v y) ?_
    (fun s σ x => σ y = s.emb (a x * b x)) ?_
  · intro u v i hi hj hk
    have hy : i ≠ y := by simpa using hk
    simp [Atom.vars, hi, hj, hy]
  · intro D M s σ x u v hu hv hvu
    have hyu : y ≠ u := Ne.symm (by simpa using hu)
    have hyv : y ≠ v := Ne.symm (by simpa using hv)
    simp only [Str.atomic, set_other hyu, set_other hyv, set_other (Ne.symm hvu),
      set_self, s.mul]

theorem eq (ha : Num Γ a) (hb : Num Γ b) : Pred Γ (fun x => a x = b x) := by
  refine binary ha hb [] Atom.eq ?_ (fun _ _ x => a x = b x) ?_
  · intro u v i hi hj _
    simp [Atom.vars, hi, hj]
  · intro D M s σ x u v _ _ hvu
    simp only [Str.atomic, set_other (Ne.symm hvu), set_self]
    exact ⟨s.inj, congrArg s.emb⟩

theorem le (ha : Num Γ a) (hb : Num Γ b) : Pred Γ (fun x => a x ≤ b x) := by
  refine binary ha hb [] Atom.le ?_ (fun _ _ x => a x ≤ b x) ?_
  · intro u v i hi hj _
    simp [Atom.vars, hi, hj]
  · intro D M s σ x u v _ _ hvu
    simp only [Str.atomic, set_other (Ne.symm hvu), set_self, s.le]

private theorem complement {p q : Γ.X → Prop} (h : Pred Γ p) (e : ∀ x, ¬ p x ↔ q x) :
    Pred Γ q := by
  obtain ⟨f, wf, fr, sat⟩ := h
  exact ⟨f.neg, wf, fr, fun s σ x hx => (not_congr (sat s σ x hx)).trans (e x)⟩

theorem lt (ha : Num Γ a) (hb : Num Γ b) : Pred Γ (fun x => a x < b x) :=
  complement (hb.le ha) (fun _ => Nat.not_le)

theorem ne (ha : Num Γ a) (hb : Num Γ b) : Pred Γ (fun x => a x ≠ b x) :=
  complement (ha.eq hb) (fun _ => Iff.rfl)

end SIT.Rep.Num
