import SIT.SharpLocalPair

/-!
# Prefix counts for arbitrary oracles on one block

A count exists for every sharply definable test (Count.exists_count).
Uniqueness, bounds and changes of one position hold independently of
the choice of defining formula. All quantifiers in Count are sharp.
-/
namespace SIT.Sharp.LocalCount
open Semantics FragBuss FragDef
variable {D : Type} {R : Ops D} {z r a b i s δ x y : D} {P Q : D → Prop}

private theorem same_leaf (h : Tree R z r P 0 i x)
    (h' : Tree R z r Q 0 i y) (e : P i ↔ Q i) : y=x := by
  rcases h with ⟨p,rfl⟩|⟨p,rfl⟩
  · exact (h'.resolve_right (fun t => t.1 (e.mp p))).2
  · exact (h'.resolve_left (fun t => p (e.mpr t.1))).2

private theorem before (H : R.Models 0) (h : Tree R z r P 0 i x)
    (h' : Tree R z r Q 0 i y) (e : P i ↔ Q i) (lt : ¬R.le s i) :
    Pair R s δ i R.one x y := by
  have hi : R.le i s := (H.discrete.total _ _).resolve_right lt
  have hs := H.discrete.discrete lt
  have hx := h.bound H
  exact ⟨hx,fun _ => H.discrete.trans ((left_add_le H _ _ _).mp hx) hs,
    fun t => False.elim (t hi),fun t => False.elim (t.2 hs),
    fun _ => same_leaf h h' e⟩

theorem Count.unique (H : R.Models 0) (g : Budget.Block H (R.len z) b r)
    (h : Count R z b r P a x) (h' : Count R z b r P a y) : x=y := by
  have t := Count.compare H (s:=R.add a b) (δ:=R.zero) g h h'
    (fun _ hi _ _ hu hv => before H hu hv Iff.rfl hi.2)
  exact (t.2.2.2.2 (fun hi => hi.2 (H.discrete.refl _))).symm

private theorem local_le (H : R.Models 0) (g : Budget.Block H (R.len z) b r)
    (h : Count R z b r (fun i => P i ∧ ¬R.le s i) a x) : Pair R s R.zero a b x x := by
  apply Count.compare H g h h
  intro i _ u v hu hv
  by_cases lt : R.le s i
  · have eu := (hu.resolve_left (fun t => t.1.2 lt)).2
    have ev := (hv.resolve_left (fun t => t.1.2 lt)).2
    subst u v
    exact ⟨H.discrete.least _,fun hi => by rwa [H.discrete.add_zero],
      fun _ => rfl,fun _ => (H.discrete.add_zero _).symm,fun _ => rfl⟩
  exact before H hu hv Iff.rfl lt

theorem Count.prefix_le (H : R.Models 0) (g : Budget.Block H (R.len z) b r)
    (h : Count R z b r (fun i => P i ∧ ¬R.le s i) a x) (hs : R.le a s) :
    R.le (R.add a x) s :=
  (local_le H g h).2.1 hs

theorem Count.prefix_zero (H : R.Models 0) (g : Budget.Block H (R.len z) b r)
    (h : Count R z b r (fun i => P i ∧ ¬R.le a i) a x) : x=R.zero := by
  apply H.discrete.antisymm _ (H.discrete.least _)
  apply (left_add_le H a _ _).mpr
  rw [H.discrete.add_zero]
  exact h.prefix_le H g (H.discrete.refl _)

private theorem local_step (H : R.Models 0) (g : Budget.Block H (R.len z) b r)
    (h : Count R z b r (fun i => P i ∧ ¬R.le s i) a x)
    (h' : Count R z b r (fun i => P i ∧ ¬R.le (R.succ s) i) a y)
    (hδ : (P s ∧ δ=R.one) ∨ (¬P s ∧ δ=R.zero)) : Pair R s δ a b x y := by
  apply Count.compare H g h h'
  intro i _ u v hu hv
  by_cases lt : R.le s i
  · have eu := (hu.resolve_left (fun t => t.1.2 lt)).2
    subst u
    refine ⟨H.discrete.least _,fun hi => by rwa [H.discrete.add_zero],fun _ => rfl,?_,?_⟩
    · intro inside
      have eq := H.discrete.antisymm lt inside.1
      subst i
      rw [H.discrete.zero_add]
      have hd : Tree R z r P 0 s δ := hδ
      exact same_leaf hd hv ⟨fun p => ⟨p,H.discrete.succ_gt _⟩,fun p => p.1⟩
    · intro out
      have gt : ¬R.le i s := by
        intro bad
        have eq := H.discrete.antisymm lt bad
        subst i
        exact out ⟨bad,H.discrete.succ_gt _⟩
      exact (hv.resolve_left (fun t => t.1.2 (H.discrete.discrete gt))).2
  have lt' : ¬R.le (R.succ s) i := fun t => lt (H.discrete.trans (lo H _ _) t)
  exact before H hu hv ⟨fun p => ⟨p.1,lt'⟩,fun p => ⟨p.1,lt⟩⟩ lt

theorem Count.prefix_step (H : R.Models 0) (g : Budget.Block H (R.len z) b r)
    (h : Count R z b r (fun i => P i ∧ ¬R.le s i) a x)
    (h' : Count R z b r (fun i => P i ∧ ¬R.le (R.succ s) i) a y)
    (lower : R.le a s) (upper : ¬R.le (R.add a b) s) :
    (P s ∧ y=R.succ x) ∨ (¬P s ∧ y=x) := by
  by_cases hp : P s
  · have u := local_step H g h h' (δ:=R.one) (Or.inl ⟨hp,rfl⟩)
    exact Or.inl ⟨hp,u.2.2.2.1 ⟨lower,upper⟩⟩
  have u := local_step H g h h' (δ:=R.zero) (Or.inr ⟨hp,rfl⟩)
  exact Or.inr ⟨hp,(u.2.2.2.1 ⟨lower,upper⟩).trans (H.discrete.add_zero _)⟩

theorem Count.congr (H : R.Models 0) (g : Budget.Block H (R.len z) b r)
    (h : Count R z b r P a x) (h' : Count R z b r Q a y)
    (e : ∀ i, R.le a i → ¬R.le (R.add a b) i → (P i ↔ Q i)) : x=y := by
  have t := Count.compare H (s:=R.add a b) (δ:=R.zero) g h h'
    (fun i hi _ _ hu hv => before H hu hv (e i hi.1 hi.2) hi.2)
  exact (t.2.2.2.2 (fun hi => hi.2 (H.discrete.refl _))).symm

end SIT.Sharp.LocalCount
