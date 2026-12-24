import SIT.Classical

/-!
# Vacuous quantification through a finite formula context

A unary predicate may be replaced by a long formula. At such a leaf
only the supplied proof of vacuity at the argument is used. The
induction never descends into the replacement formula.
-/

namespace SIT

variable {P R : Type} {b : List Fm} {w x y : Nat}

namespace Form

/-- Bounded binders and their bounds must be distinct variables. -/
def WF : Form P → Prop
  | .atom _ | .hole .. => True
  | .imp A B | .iff A B => A.WF ∧ B.WF
  | .neg A | .all _ A => A.WF
  | .bd x y A => x ≠ y ∧ A.WF

/-- The variable w has no free occurrence. The bound variable in
    a bounded quantifier binds only in its body. -/
def Fresh (w : Nat) : Form P → Prop
  | .atom a => w ∉ a.vars
  | .hole _ x => w ≠ x
  | .imp A B | .iff A B => A.Fresh w ∧ B.Fresh w
  | .neg A => A.Fresh w
  | .all x A => w = x ∨ A.Fresh w
  | .bd x y A => w ≠ y ∧ (w = x ∨ A.Fresh w)

theorem bounded_wf {A : Form P} (ha : A.bounded = true) : A.WF := by
  induction A with
  | atom _ => exact True.intro
  | hole _ _ | all _ _ _ => cases ha
  | neg A ih => exact ih ha
  | imp A B ia ib | iff A B ia ib =>
    exact ⟨ia (Bool.and_eq_true_iff.mp ha).1, ib (Bool.and_eq_true_iff.mp ha).2⟩
  | bd x y A ih =>
    simp only [bounded, Bool.and_eq_true, bne_iff_ne] at ha
    exact ⟨ha.1, ih ha.2⟩

theorem fresh_of_not_mem_vars {A : Form P} (h : w ∉ A.vars) : A.Fresh w := by
  induction A with
  | atom _ => exact h
  | hole _ _ => simpa [Fresh, vars] using h
  | imp A B ia ib | iff A B ia ib =>
    simp only [vars, List.mem_append, not_or] at h
    exact ⟨ia h.1, ib h.2⟩
  | neg A ih => exact ih h
  | all x A ih => exact Or.inr (ih (fun hw => h (.tail _ hw)))
  | bd x y A ih =>
    simp only [vars, List.mem_cons, not_or] at h
    exact ⟨h.2.1, Or.inr (ih h.2.2)⟩

@[simp] theorem subst_hole_id (A : Form P) :
    A.subst (fun i x => Form.hole i x) = A := by
  induction A <;> simp_all [subst]

end Form

namespace HProp

/-- Logical rules needed by the structural proof. -/
structure Modal (pr : Form P → Prop) : Prop extends Core pr where
  gen (x : Nat) {A : Form P} : pr A → pr (.all x A)
  dist (x A B) : pr ((Form.all x (A.imp B)).imp ((Form.all x A).imp (.all x B)))
  t (x A) : pr ((Form.all x A).imp A)
  four (x A) : pr ((Form.all x A).imp (.all x (.all x A)))
  comm (x y A) : pr ((Form.all x (.all y A)).imp (.all y (.all x A)))
  five (x A) : pr ((Form.all x A).neg.imp (.all x (Form.all x A).neg))
  iL (A B : Form P) : pr ((A.iff B).imp (A.imp B))
  iR (A B : Form P) : pr ((A.iff B).imp (B.imp A))
  iI (A B : Form P) : pr ((A.imp B).imp ((B.imp A).imp (A.iff B)))
  atomVac (a : Atom) (x : Nat) : x ∉ a.vars → pr ((Form.atom a).imp (.all x (.atom a)))
  bd (x y : Nat) (A : Form P) : x ≠ y →
    pr ((Form.bd x y A).iff (.all x ((Form.atom (.le x y)).imp A)))

namespace Modal

variable {pr : Form P → Prop} (d : Modal pr) {A B : Form P}
include d

theorem allMono (h : pr (A.imp B)) (x : Nat) :
    pr ((Form.all x A).imp (.all x B)) :=
  d.mp (d.dist x A B) (d.gen x h)

theorem vac_neg (h : pr (A.imp (.all w A))) :
    pr (A.neg.imp (.all w A.neg)) :=
  d.chain (d.chain (d.mp (d.cp _ _) (d.t w A)) (d.five w A))
    (d.allMono (d.mp (d.cp _ _) h) w)

theorem vac_imp (ha : pr (A.imp (.all w A))) (hb : pr (B.imp (.all w B))) :
    pr ((A.imp B).imp (.all w (A.imp B))) :=
  d.mp (d.mp (d.casesImp A B (.all w (A.imp B)))
    (d.chain (d.vac_neg ha) (d.allMono (d.absurd A B) w)))
    (d.chain hb (d.allMono (d.k B A) w))

theorem vac_iff (ha : pr (A.imp (.all w A))) (hb : pr (B.imp (.all w B))) :
    pr ((A.iff B).imp (.all w (A.iff B))) := by
  have hl := d.chain (d.iL A B) (d.vac_imp ha hb)
  have hr := d.chain (d.iR A B) (d.vac_imp hb ha)
  have hi := d.allMono (d.iI A B) w
  exact d.under (d.chain (d.chain hl hi) (d.dist w (B.imp A) (A.iff B))) hr

theorem vac_all (x : Nat) (ha : w = x ∨ pr (A.imp (.all w A))) :
    pr ((Form.all x A).imp (.all w (.all x A))) := by
  rcases ha with rfl | h
  · exact d.four w A
  · exact d.chain (d.allMono h x) (d.comm x w A)

theorem vac_bd (hxy : x ≠ y) (hwy : w ≠ y) (ha : w = x ∨ pr (A.imp (.all w A))) :
    pr ((Form.bd x y A).imp (.all w (.bd x y A))) := by
  let B : Form P := .all x ((Form.atom (.le x y)).imp A)
  have hv : pr (B.imp (.all w B)) := by
    by_cases h : w = x
    · exact d.vac_all x (Or.inl h)
    · have hl := d.atomVac (.le x y) w (by simp [Atom.vars, h, hwy])
      exact d.vac_all x (Or.inr (d.vac_imp hl (ha.resolve_left h)))
  have he := d.bd x y A hxy
  exact d.chain (d.chain (d.mp (d.iL _ _) he) hv)
    (d.allMono (d.mp (d.iR _ _) he) w)

/-- Vacuity of the translated context for every replacement satisfying
    the atomic rule at w. -/
theorem vac_subst {A : Form R} (f : R → Nat → Form P)
    (hwf : A.WF) (hs : A.Fresh w)
    (hv : ∀ i z, w ≠ z → pr ((f i z).imp (.all w (f i z)))) :
    pr ((A.subst f).imp (.all w (A.subst f))) := by
  induction A with
  | atom a => exact d.atomVac a w hs
  | hole i z => exact hv i z hs
  | neg A ih => exact d.vac_neg (ih hwf hs)
  | imp A B ia ib => exact d.vac_imp (ia hwf.1 hs.1) (ib hwf.2 hs.2)
  | iff A B ia ib => exact d.vac_iff (ia hwf.1 hs.1) (ib hwf.2 hs.2)
  | all x A ih => exact d.vac_all x (Or.imp_right (ih hwf) hs)
  | bd x y A ih => exact d.vac_bd hwf.1 hs.1 (Or.imp_right (ih hwf.2) hs.2)

end Modal

theorem hilbertModal (b : List Fm) (P : Type) : Modal (@Provable P b) where
  toCore := HProp.hilbert b P
  gen x _ h := Provable.gen x h
  dist x A B := .ax (.dist x A B)
  t x A := .ax (.t x A)
  four x A := .ax (.four x A)
  comm x y A := .ax (.comm x y A)
  five x A := .ax (.five x A)
  iL A B := .ax (.iL A B)
  iR A B := .ax (.iR A B)
  iI A B := .ax (.iI A B)
  atomVac a x h := .ax (.atomVac a x h)
  bd x y A h := .ax (.bd x y A h)

end HProp

theorem Provable.vac_subst {A : Form R} (f : R → Nat → Form P)
    (hwf : A.WF) (hs : A.Fresh w)
    (hv : ∀ i z, w ≠ z → Provable b ((f i z).imp (.all w (f i z)))) :
    Provable b ((A.subst f).imp (.all w (A.subst f))) :=
  (HProp.hilbertModal b P).vac_subst f hwf hs hv

theorem Provable.vac_of_fresh {A : Form P} (hwf : A.WF) (hs : A.Fresh w) :
    Provable b (A.imp (.all w A)) := by
  simpa only [Form.subst_hole_id] using
    (Provable.vac_subst (b := b) (P := P) (fun i z => .hole i z) hwf hs
      (fun i z h => .ax (.holeVac i z w h)))

end SIT
