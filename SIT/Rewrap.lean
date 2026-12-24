import SIT.Structural
import SIT.Template

/-!
# Introducing and removing the universal prefix

The context A is fixed. Its predicate letters may be instantiated by
arbitrary bodies. A proof of vacuity for the context descends only to
the predicate leaves, where the guarded translation supplies a proof.
We then compose the proofs for all the quantifiers in W.
-/

namespace SIT
open Form Replay

variable {P : Type} {b : List Fm} {A B : Form P} {W : List Nat} {w : Nat}

namespace Uniform

theorem modal (b : List Fm) (P : Type) : HProp.Modal (@Uniform P b) where
  toCore := Uniform.core b P
  gen x _ h := Uniform.gen x h
  dist _ _ _ := .ofAx fun _ => .dist _ _ _
  t _ _ := .ofAx fun _ => .t _ _
  four _ _ := .ofAx fun _ => .four _ _
  comm _ _ _ := .ofAx fun _ => .comm _ _ _
  five _ _ := .ofAx fun _ => .five _ _
  iL _ _ := .ofAx fun _ => .iL _ _
  iR _ _ := .ofAx fun _ => .iR _ _
  iI _ _ := .ofAx fun _ => .iI _ _
  atomVac a x h := .ofAx fun _ => .atomVac a x h
  bd x y _ h := .ofAx fun _ => .bd x y _ h

theorem iff_of_imp (h : Uniform b (A.imp B)) (g : Uniform b (B.imp A)) :
    Uniform b (A.iff B) :=
  (((modal b P).iI A B).mp h).mp g

/-- The only freshness test is on the fixed context before substitution. -/
theorem pass_vac (v : Nat) (hw : w ∈ W) (ha : A.WF) (hf : A.Fresh w) :
    Uniform b ((A.subst (pass W v)).imp (.all w (A.subst (pass W v)))) :=
  (modal b P).vac_subst (pass W v) ha hf
    (fun i x hx => Uniform.fragment
      ((fol P).slot_vac W v (.hole i v) x hx (Or.inr hw)))

theorem wrap_of_vac (A : Form P) (W : List Nat)
    (h : ∀ x ∈ W, Uniform b (A.imp (.all x A))) :
    Uniform b (A.imp ((fol P).prefix W A)) := by
  induction W with
  | nil => exact (core b P).identity A
  | cons x xs ih =>
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact (core b P).chain (h x (List.mem_cons_self ..)) ((modal b P).allMono hs x)

theorem rewrap (v : Nat) (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    Uniform b ((A.subst (pass W v)).imp ((fol P).prefix W (A.subst (pass W v)))) :=
  wrap_of_vac _ W (fun x hx => pass_vac v hx ha (hf x hx))

theorem unwrap (A : Form P) (W : List Nat) :
    Uniform b (((fol P).prefix W A).imp A) :=
  fragment ((fol P).prefix_elim W A)

theorem rewrap_iff (v : Nat) (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    Uniform b ((A.subst (pass W v)).iff ((fol P).prefix W (A.subst (pass W v)))) :=
  iff_of_imp (rewrap v ha hf) (unwrap _ W)

/-- Transport through the guard without making a substitution in the body. -/
theorem atVar_mono (h : Uniform b (A.imp B)) (v t : Nat) :
    Uniform b (((fol P).atVar v A t).imp ((fol P).atVar v B t)) := by
  unfold Logic.atVar
  split
  · exact h
  · exact (modal b P).allMono ((core b P).post h (Form.eq v t)) v

theorem rewrap_at (v t : Nat) (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    Uniform b (((fol P).atVar v (A.subst (pass W v)) t).iff
      ((fol P).slot W v (A.subst (pass W v)) t)) :=
  iff_of_imp ((rewrap v ha hf).atVar_mono v t) ((unwrap _ W).atVar_mono v t)

end Uniform

/-- The constant depends on the fixed formula and variable conventions.
    The bodies need only satisfy the length bound. -/
theorem rewrap_linear (b : List Fm) (W : List Nat) (v : Nat) (A : Form P)
    (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    ∃ k, ∀ n (f : P → Fm), (∀ i, (f i).len ≤ n) →
      let body := A.subst (fun i x => (fol Empty).slot W v (f i) x)
      Block (H b Empty) weight [] (body.iff ((fol Empty).prefix W body)) (k * (n+1)) := by
  obtain ⟨k, hk⟩ := (Uniform.rewrap_iff (b := b) v ha hf).linear
  refine ⟨k, fun n f h => ?_⟩
  have he := hk n f h
  change Block _ _ _ ((inst f _).iff (inst f ((fol P).prefix W _))) _ at he
  rw [inst_prefix, inst_pass] at he
  exact he

theorem inst_atVar (v t : Nat) (f : P → Fm) (A : Form P) :
    inst f ((fol P).atVar v A t) = (fol Empty).atVar v (inst f A) t := by
  unfold Logic.atVar
  split <;> rfl

/-- The cost bound also applies at a non-distinguished argument of
    the predicate, including the external equality guard. -/
theorem rewrap_at_linear (b : List Fm) (W : List Nat) (v t : Nat) (A : Form P)
    (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    ∃ k, ∀ n (f : P → Fm), (∀ i, (f i).len ≤ n) →
      let body := A.subst (fun i x => (fol Empty).slot W v (f i) x)
      Block (H b Empty) weight []
        (((fol Empty).atVar v body t).iff ((fol Empty).slot W v body t)) (k * (n+1)) := by
  obtain ⟨k, hk⟩ := (Uniform.rewrap_at (b := b) v t ha hf).linear
  refine ⟨k, fun n f h => ?_⟩
  have he := hk n f h
  change Block _ _ _ ((inst f ((fol P).atVar v _ t)).iff
    (inst f ((fol P).atVar v ((fol P).prefix W _) t))) _ at he
  rw [inst_atVar, inst_atVar, inst_prefix, inst_pass] at he
  exact he

end SIT

namespace SIT.HProp.Modal

open Form
variable {P R : Type} {pr : Form P → Prop} (d : HProp.Modal pr)
  {A B C D : Form P}
include d

theorem eqv_intro (p : pr (A.imp B)) (q : pr (B.imp A)) : pr (A.iff B) :=
  d.mp (d.mp (d.iI A B) p) q

theorem eqv_refl (A : Form P) : pr (A.iff A) :=
  d.eqv_intro (d.identity A) (d.identity A)

theorem eqv_fwd (p : pr (A.iff B)) : pr (A.imp B) := d.mp (d.iL A B) p

theorem eqv_rev (p : pr (A.iff B)) : pr (B.imp A) := d.mp (d.iR A B) p

theorem eqv_symm (p : pr (A.iff B)) : pr (B.iff A) :=
  d.eqv_intro (d.eqv_rev p) (d.eqv_fwd p)

theorem eqv_trans (p : pr (A.iff B)) (q : pr (B.iff C)) : pr (A.iff C) :=
  d.eqv_intro (d.chain (d.eqv_fwd p) (d.eqv_fwd q))
    (d.chain (d.eqv_rev q) (d.eqv_rev p))

theorem eqv_imp (p : pr (A.iff B)) (q : pr (C.iff D)) :
    pr ((A.imp C).iff (B.imp D)) :=
  d.eqv_intro
    (d.chain (d.pre (d.eqv_rev p) C) (d.post (d.eqv_fwd q) B))
    (d.chain (d.pre (d.eqv_fwd p) D) (d.post (d.eqv_rev q) A))

theorem eqv_iff (p : pr (A.iff B)) (q : pr (C.iff D)) :
    pr ((A.iff C).iff (B.iff D)) := by
  have pf := d.eqv_imp p q
  have pr' := d.eqv_imp q p
  exact d.eqv_intro
    (d.under
      (d.chain (d.chain (d.iL A C) (d.eqv_fwd pf)) (d.iI B D))
      (d.chain (d.iR A C) (d.eqv_fwd pr')))
    (d.under
      (d.chain (d.chain (d.iL B D) (d.eqv_rev pf)) (d.iI A C))
      (d.chain (d.iR B D) (d.eqv_rev pr')))

theorem eqv_all (x : Nat) (p : pr (A.iff B)) :
    pr ((Form.all x A).iff (.all x B)) :=
  d.eqv_intro (d.allMono (d.eqv_fwd p) x) (d.allMono (d.eqv_rev p) x)

/-- Logical equivalences at the predicate leaves propagate through every
    constructor of a well-formed outer context. -/
theorem congr_subst (context : Form R) (hwf : context.WF)
    (f g : R → Nat → Form P) (h : ∀ i t, pr ((f i t).iff (g i t))) :
    pr ((context.subst f).iff (context.subst g)) := by
  induction context with
  | atom a => exact d.eqv_refl _
  | hole i t => exact h i t
  | imp _ _ ih jh => exact d.eqv_imp (ih hwf.1) (jh hwf.2)
  | iff _ _ ih jh => exact d.eqv_iff (ih hwf.1) (jh hwf.2)
  | all x _ ih => exact d.eqv_all x (ih hwf)
  | neg _ ih =>
    exact d.eqv_intro (d.mp (d.cp _ _) (d.eqv_rev (ih hwf)))
      (d.mp (d.cp _ _) (d.eqv_fwd (ih hwf)))
  | bd x y body ih =>
    have hl := d.eqv_refl (.atom (.le x y))
    have he := d.eqv_all x (d.eqv_imp hl (ih hwf.2))
    exact d.eqv_trans (d.bd x y (body.subst f) hwf.1)
      (d.eqv_trans he (d.eqv_symm (d.bd x y (body.subst g) hwf.1)))

end SIT.HProp.Modal

namespace SIT

variable {P R : Type} {b : List Fm} {W : List Nat}

/-- Every predicate in the fixed outer context is given a fixed inner
    context. The one proof works for every choice of the actual inner
    predicate bodies. -/
theorem Uniform.rewrap_context (v : Nat) (outer : Form R) (houter : outer.WF)
    (inner : R → Form P) (hwf : ∀ i, (inner i).WF)
    (hf : ∀ i x, x ∈ W → (inner i).Fresh x) :
    Uniform b ((outer.subst (fun i => (fol P).atVar v ((inner i).subst (pass W v)))).iff
      (outer.subst (fun i => (fol P).slot W v ((inner i).subst (pass W v))))) :=
  (Uniform.modal b P).congr_subst outer houter _ _
    (fun i t => Uniform.rewrap_at v t (hwf i) (hf i))

end SIT
