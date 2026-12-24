import SIT.Param

/-!
# Closure of represented arithmetic data under operations and comparisons

The two arguments of a binary relation are bound outside the names
used by the context. Locality preserves the interpretation of the
parameters during each such update.
-/

namespace SIT.Param.Num

open Semantics Form DSL

variable {Γ : Ctx} {a b : Fun Γ}

theorem const (Γ : Ctx) (n : Nat) : Num Γ (fun m _ => m.R.emb n) := by
  intro y _
  refine ⟨Numeral.num y n, Numeral.wf y n, ?_, ?_⟩
  · exact fun _ hi => Numeral.fresh n (fun h => hi (List.mem_cons.mpr (.inl h)))
  · exact fun s σ _ _ => s.R.toStandard.num_iff σ y n

/-- Bind both values and test the final relation. The names in extra
    are reserved for the relation, for example the output of addition. -/
private theorem binary (ha : Num Γ a) (hb : Num Γ b) (extra : List Nat)
    (R : Nat → Nat → Atom)
    (fr : ∀ u v i, i ≠ u → i ≠ v → i ∉ extra → i ∉ (R u v).vars)
    (P : ∀ m : Model, Val m.D → Γ.X m → Prop)
    (test : ∀ (s : Model) (σ : Val s.D) (x : Γ.X s)
      (u v : Nat), u ∉ extra → v ∉ extra → v ≠ u →
      (s.M.atomic (set (set σ u (a s x)) v (b s x)) (R u v) ↔ P s σ x)) :
    ∃ f : Fm, f.WF ∧ (∀ i, i ∉ extra ++ Γ.names → f.Fresh i) ∧
      ∀ (s : Model) (σ : Val s.D) (x : Γ.X s),
        Γ.sat s σ x → (s.M.sat σ f ↔ P s σ x) := by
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
  · intro s σ x hx
    have hs (d : s.D) : Γ.sat s (set σ u d) x := by
      apply Γ.localize hx
      intro i hi
      exact set_other (fun (e : i = u) => hu.2 (e ▸ hi)) σ d
    have ht (d e : s.D) : Γ.sat s (set (set σ u d) v e) x := by
      apply Γ.localize (hs d)
      intro i hi
      exact set_other (fun (z : i = v) => hv.2.2 (z ▸ hi)) _ _
    have hA (d : s.D) : s.M.sat (set σ u d) A ↔ d = a s x := by
      rw [ac s _ x (hs d), set_self]
    have hB (d e : s.D) :
        s.M.sat (set (set σ u d) v e) B ↔ e = b s x := by
      rw [bc s _ x (ht d e), set_self]
    simp only [Str.sat_ex, Str.sat_conj, hA, hB, exists_eq_left]
    exact test s σ x u v hu.1 hv.2.1 hv.1

theorem add (ha : Num Γ a) (hb : Num Γ b) : Num Γ (fun m x => m.R.addFn (a m x) (b m x)) := by
  intro y _
  refine binary ha hb [y] (fun u v => .add u v y) ?_
    (fun s σ x => σ y = s.R.addFn (a s x) (b s x)) ?_
  · intro u v i hi hj hk
    have hy : i ≠ y := by simpa using hk
    simp [Atom.vars, hi, hj, hy]
  · intro s σ x u v hu hv hvu
    have hyu : y ≠ u := Ne.symm (by simpa using hu)
    have hyv : y ≠ v := Ne.symm (by simpa using hv)
    simp only [Str.atomic, set_other hyu, set_other hyv, set_other (Ne.symm hvu),
      set_self, s.R.add_iff]
    exact eq_comm

theorem mul (ha : Num Γ a) (hb : Num Γ b) : Num Γ (fun m x => m.R.mulFn (a m x) (b m x)) := by
  intro y _
  refine binary ha hb [y] (fun u v => .mul u v y) ?_
    (fun s σ x => σ y = s.R.mulFn (a s x) (b s x)) ?_
  · intro u v i hi hj hk
    have hy : i ≠ y := by simpa using hk
    simp [Atom.vars, hi, hj, hy]
  · intro s σ x u v hu hv hvu
    have hyu : y ≠ u := Ne.symm (by simpa using hu)
    have hyv : y ≠ v := Ne.symm (by simpa using hv)
    simp only [Str.atomic, set_other hyu, set_other hyv, set_other (Ne.symm hvu),
      set_self, s.R.mul_iff]
    exact eq_comm

theorem eq (ha : Num Γ a) (hb : Num Γ b) : Pred Γ (fun m x => a m x = b m x) := by
  refine binary ha hb [] Atom.eq ?_ (fun m _ x => a m x = b m x) ?_
  · intro u v i hi hj _
    simp [Atom.vars, hi, hj]
  · intro s σ x u v _ _ hvu
    simp only [Str.atomic, set_other (Ne.symm hvu), set_self]

theorem le (ha : Num Γ a) (hb : Num Γ b) : Pred Γ (fun m x => m.M.le (a m x) (b m x)) := by
  refine binary ha hb [] Atom.le ?_ (fun m _ x => m.M.le (a m x) (b m x)) ?_
  · intro u v i hi hj _
    simp [Atom.vars, hi, hj]
  · intro s σ x u v _ _ hvu
    simp only [Str.atomic, set_other (Ne.symm hvu), set_self]

private theorem complement {p q : Rel Γ} (h : Pred Γ p) (e : ∀ m x, ¬ p m x ↔ q m x) :
    Pred Γ q := by
  obtain ⟨f, wf, fr, sat⟩ := h
  exact ⟨f.neg, wf, fr, fun s σ x hx => (not_congr (sat s σ x hx)).trans (e s x)⟩

theorem lt (ha : Num Γ a) (hb : Num Γ b) : Pred Γ (fun m x => m.R.LT (a m x) (b m x)) :=
  complement (hb.le ha) (fun _ _ => Iff.rfl)

theorem ne (ha : Num Γ a) (hb : Num Γ b) : Pred Γ (fun m x => a m x ≠ b m x) :=
  complement (ha.eq hb) (fun _ _ => Iff.rfl)

/-- Test any unary formula at a represented value. The graph is evaluated
    before binding 2, so 2 may itself be among the parameter names. -/
theorem test (h : Num Γ a) {b : Fm} (w : b.WF) (v : ∀ i, i ≠ 2 → b.Fresh i) :
    Pred Γ (fun m x => m.M.sat (fun _ => a m x) b) := by
  let y := spare (2 :: Γ.names)
  have hy : y ∉ 2 :: Γ.names := spare_not_mem _
  simp only [List.mem_cons, not_or] at hy
  obtain ⟨A, aw, af, ac⟩ := h y hy.2
  refine ⟨ex y (conj A (ex 2 (conj (Form.eq 2 y) b))), ⟨aw, True.intro, w⟩, ?_, ?_⟩
  · intro i hi
    by_cases e : i = y
    · exact Or.inl e
    refine Or.inr ⟨af i (by simp [e, hi]), ?_⟩
    by_cases k : i = 2
    · exact Or.inl k
    exact Or.inr ⟨by simp [Form.eq, Fresh, Atom.vars, k, e], v i k⟩
  · intro m σ x hx
    have graph (d : m.D) : m.M.sat (set σ y d) A ↔ d = a m x := by
      have hs : Γ.sat m (set σ y d) x := by
        apply Γ.localize hx
        intro i hi
        exact set_other (fun (e : i = y) => hy.2 (e ▸ hi)) σ d
      rw [ac m _ x hs, set_self]
    simp only [Str.sat_ex, Str.sat_conj, graph, exists_eq_left, Form.eq, Str.sat,
      Str.atomic, set_other hy.1, set_self]
    apply m.M.sat_free
    intro i hi
    by_cases e : i = 2
    · subst i; exact set_self _ _ _
    · exact (hi (v i e)).elim

end SIT.Param.Num
