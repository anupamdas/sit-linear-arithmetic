import SIT.FragMSPTotal

/-!
# Uniform elimination of terms involving MSP

The same old formula must work in every basic structure, before
induction in the enlarged language has been established. A computed
value is passed to its continuation by a bounded existential. The
bound for an MSP output is its input, even for nonstandard shifts.
-/
namespace SIT.FragBuss.Elim
open Semantics FragRank

structure Base where
  D : Type
  R : Ops D
  h : R.Basic

abbrev Pred := ∀ m : Base, Val m.D → Prop

def Rep (i : Nat) (P : Pred) :=
  ∃ a : Formula, a.plain = true ∧ a.test i = true ∧ ∀ m : Base, ∀ σ, m.R.sat σ a ↔ P m σ

variable {P Q : Pred} {i k : Nat} {ρ : Nat → Nat}

theorem Rep.congr (h : Rep i P) (e : ∀ m σ, P m σ ↔ Q m σ) : Rep i Q :=
  (funext fun m => funext fun σ => propext (e m σ) : P = Q) ▸ h

theorem Rep.and (h : Rep i P) (g : Rep i Q) : Rep i (fun m σ => P m σ ∧ Q m σ) := by
  obtain ⟨a,p,t,s⟩ := h
  obtain ⟨b,q,u,r⟩ := g
  obtain ⟨ba,ra⟩ := Formula.test_iff.mp t
  obtain ⟨bb,rb⟩ := Formula.test_iff.mp u
  exact ⟨.neg (.imp a (.neg b)),by simp [Formula.plain,p,q],
    Formula.test_iff.mpr ⟨by simp [Formula.bounded,ba,bb],Nat.max_le.mpr ⟨ra,rb⟩⟩,
    by simp [Ops.sat,s,r,Classical.not_imp]⟩

theorem Rep.or (h : Rep i P) (g : Rep i Q) : Rep i (fun m σ => P m σ ∨ Q m σ) := by
  obtain ⟨a,p,t,s⟩ := h
  obtain ⟨b,q,u,r⟩ := g
  obtain ⟨ba,ra⟩ := Formula.test_iff.mp t
  obtain ⟨bb,rb⟩ := Formula.test_iff.mp u
  exact ⟨.imp (.neg a) b,by simp [Formula.plain,p,q],
    Formula.test_iff.mpr ⟨by simp [Formula.bounded,ba,bb],Nat.max_le.mpr ⟨ra,rb⟩⟩,
    fun m σ => by rw [Ops.sat,Ops.sat,s,r]; exact Classical.or_iff_not_imp_left.symm⟩

theorem Rep.ex (hi : 1 ≤ i) {t : Term} (hp : t.plain = true) (ho : t.omits k = true)
    (h : Rep i P) : Rep i (fun m σ => ∃ v, m.R.le v (m.R.eval σ t) ∧ P m (set σ k v)) := by
  obtain ⟨a,p,u,s⟩ := h
  obtain ⟨ba,ra⟩ := Formula.test_iff.mp u
  refine ⟨.bex k t a, by simp [Formula.plain,p,hp],Formula.test_iff.mpr
    ⟨by simp [Formula.bounded,ho,ba],?_⟩,?_⟩
  · rw [Formula.rank]
    split
    · exact ra
    · exact Nat.max_le.mpr ⟨hi,ra⟩
  · intro m σ
    simp only [Ops.sat,s,m.R.eval_set _ _ _ _ ho]

/-- Graph over the old language. Only the boundary witness is quantified. -/
def graph (x y q u : Nat) : Formula :=
  let pair := fun (a b : Formula) => Formula.neg (.imp a (.neg b))
  let p := Term.succ (.var u)
  .imp (.neg (pair (.le (.len (.var x)) (.var y)) (.eq (.var q) .zero)))
    (.bex u (.var x) (pair (.le p (.var x))
      (pair (.eq (.len (.var u)) (.var y))
        (pair (.eq (.len p) (.succ (.var y)))
          (pair (.le (.mul (.var q) p) (.var x))
            (.neg (.le (.mul (.succ (.var q)) p) (.var x))))))))

theorem graph_rep (hi : 1 ≤ i) {x y q u : Nat} (hx : x ≠ u) (hy : y ≠ u) (hq : q ≠ u) :
    Rep i (fun m σ => m.R.msp (σ x) (σ y) = σ q) := by
  refine ⟨graph x y q u,rfl,Formula.mono hi ?_,?_⟩
  · simp [graph,Formula.test,Formula.bounded,Term.omits,Ne.symm hx]
    exact Nat.le_refl 1
  intro m σ
  dsimp only
  rw [← m.h.msp_iff]
  rw [graph,Ops.sat,Ops.sat,← Classical.or_iff_not_imp_left]
  simp [graph,Ops.sat,Ops.eval,Semantics.set,hx,hy,hq,Classical.not_imp,
    ← Classical.or_iff_not_imp_left,Ops.Shift,Ops.ShiftGraph]
  constructor
  · rintro (h|⟨v,_,hv⟩)
    · exact Or.inl h
    exact Or.inr ⟨v,hv⟩
  · rintro (h|⟨v,l,hv⟩)
    · exact Or.inl h
    exact Or.inr ⟨v,m.h.discrete.trans ((m.h.discrete.le_iff _ _).mpr ⟨m.R.one,rfl⟩) l,l,hv⟩

def Scope (k : Nat) (ρ : Nat → Nat) := ∀ j, ρ j < k

theorem Scope.mono (h : Scope k ρ) {j : Nat} (e : k ≤ j) : Scope j ρ :=
  fun i => Nat.lt_of_lt_of_le (h i) e

theorem Scope.set_eq {D : Type} (h : Scope k ρ) {j : Nat} (e : k ≤ j) (σ : Val D) (d : D) :
    (set σ j d) ∘ ρ = σ ∘ ρ := by
  funext i
  exact set_other (Nat.ne_of_lt (Nat.lt_of_lt_of_le (h i) e)) σ d

theorem Scope.extend (h : Scope k ρ) (x : Nat) : Scope (k+1) (set ρ x k) := by
  intro j
  by_cases e : j = x
  · simp [e]
  rw [set_other e]
  exact Nat.lt.step (h j)

theorem Scope.updated {D : Type} (h : Scope k ρ) (σ : Val D) (x : Nat) (d : D) :
    (set σ k d) ∘ (set ρ x k) = set (σ ∘ ρ) x d := by
  funext i
  by_cases e : i = x
  · simp [e]
  simp only [Function.comp_apply,set_other e,set_other (Nat.ne_of_lt (h i))]

def Stable (k : Nat) (F : ∀ m : Base, Val m.D → m.D → Prop) :=
  ∀ j, k ≤ j → ∀ m σ d v, F m (set σ j d) v ↔ F m σ v

def Value (i k : Nat) (v : ∀ m : Base, Val m.D → m.D) :=
  ∀ ⦃F : ∀ m : Base, Val m.D → m.D → Prop⦄, Stable k F →
    (∀ j, k ≤ j → Rep i (fun m σ => F m σ (σ j))) →
    Rep i (fun m σ => F m σ (v m σ))

theorem assign (hi : 1 ≤ i) {t : Term} (hp : t.plain = true) (ho : t.omits k = true)
    (v : ∀ m : Base, Val m.D → m.D)
    (hv : ∀ (m : Base) σ, m.R.le (v m σ) (m.R.eval σ t))
    (he : ∀ m σ d, v m (set σ k d) = v m σ)
    (h : Rep i (fun m σ => v m σ = σ k)) : Value i k v := by
  intro F sf body
  refine (Rep.ex hi hp ho (h.and (body k (Nat.le_refl _)))).congr ?_
  intro m σ
  simp only [he,set_self,sf k (Nat.le_refl _)]
  exact ⟨by rintro ⟨d,_,rfl,p⟩; exact p, fun p => ⟨_,hv m σ,rfl,p⟩⟩

theorem plain (hi : 1 ≤ i) (t : Term) (hp : t.plain = true) (ho : t.omits k = true) :
    Value i k (fun m σ => m.R.eval σ t) := by
  apply assign hi hp ho _ (fun m _ => m.h.discrete.refl _) (fun m σ d => m.R.eval_set σ k d t ho)
  exact ⟨.eq t (.var k),by simp [Formula.plain,Term.plain,hp],Formula.test_iff.mpr
    ⟨rfl,Nat.zero_le _⟩,fun _ _ => Iff.rfl⟩

theorem shift (hi : 1 ≤ i) {x y : Nat} (hx : x < k) (hy : y < k) :
    Value i k (fun m σ => m.R.msp (σ x) (σ y)) := by
  apply assign hi (t := .var x) rfl (by simp [Term.omits,show k ≠ x by omega])
  · exact fun m σ => Ops.Shift.bound m.h.discrete ((m.h.msp_iff _ _ _).mpr rfl)
  · intro m σ d
    rw [set_other (Nat.ne_of_lt hx),set_other (Nat.ne_of_lt hy)]
  · exact graph_rep hi (u := k+1) (by omega) (by omega) (by omega)

end SIT.FragBuss.Elim
