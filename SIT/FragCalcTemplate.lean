import SIT.FragCalcCanonical
import SIT.Rewrap

/-!
# Stable proof templates for fragments

Adapted from Uniform, Stable and Rewrap. All fixed arithmetic leaves
use only the selected induction matrices. No auxiliary predicate is
introduced into induction. Replacements need no freshness constraint.
-/

namespace SIT.FragCalc
open Form Replay
variable {ι : Fm → Bool} {P : Type} {b : List Fm} {A B : Form P}
def Uniform (ι : Fm → Bool) (b : List Fm) (A : Form P) : Prop :=
  ∃ p : List (Form P), ∀ f : P → Fm,
    Derivation (H ι b Empty) [] (p.map (inst f) ++ [inst f A])

theorem Uniform.ofAx (h : ∀ f : P → Fm, Ax ι b Empty (inst f A)) : Uniform ι b A :=
  ⟨[], fun f => Derivation.single (.ax (h f))⟩

theorem Uniform.mp (h : Uniform ι b (A.imp B)) (ha : Uniform ι b A) : Uniform ι b B := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := ha
  refine ⟨(p ++ [A.imp B]) ++ (q ++ [A]), fun f => ?_⟩
  simp only [List.map_append, List.map_cons, List.map_nil]
  refine ((hp f).append_independent (hq f)).snoc (.mp (a := inst f A) (by simp) ?_)
  simp [H, inst, subst]

theorem Uniform.gen (x : Nat) (h : Uniform ι b A) : Uniform ι b (all x A) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p ++ [A], fun f => ?_⟩
  simp only [List.map_append, List.map_cons, List.map_nil]
  exact (hp f).snoc (.gen x (a := inst f A) (by simp))

theorem Uniform.linear (h : Uniform ι b A) :
    ∃ k, ∀ n (f : P → Fm), (∀ i, (f i).len ≤ n) →
      Block (H ι b Empty) weight [] (inst f A) (k * (n+1)) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨cost weight (p ++ [A]), fun n f hf => ⟨_, hp f, ?_⟩⟩
  simpa only [List.map_append, List.map_cons, List.map_nil] using inst_cost (p ++ [A]) f hf

theorem Uniform.prove (h : Uniform ι b A) (f : P → Fm) : Provable ι b (inst f A) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_, hp f⟩

inductive Stable {P : Type} (ι : Fm → Bool) (b : List Fm) : Form P → Prop where
  | fixed {a : Fm} (h : Ax ι b Empty a) : Stable ι b a.embed
  | mp {a c} (hi : Stable ι b (imp a c)) (ha : Stable ι b a) : Stable ι b c
  | gen (x : Nat) {a} (ha : Stable ι b a) : Stable ι b (all x a)
  | k (A B) : Stable ι b (imp A (imp B A))
  | s (A B C) : Stable ι b (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))
  | cl (A B) : Stable ι b (imp (imp (neg A) (neg B)) (imp B A))
  | iL (A B) : Stable ι b (imp (iff A B) (imp A B))
  | iR (A B) : Stable ι b (imp (iff A B) (imp B A))
  | iI (A B) : Stable ι b (imp (imp A B) (imp (imp B A) (iff A B)))
  | dist (x A B) : Stable ι b (imp (all x (imp A B)) (imp (all x A) (all x B)))
  | t (x A) : Stable ι b (imp (all x A) A)
  | four (x A) : Stable ι b (imp (all x A) (all x (all x A)))
  | comm (x y A) : Stable ι b (imp (all x (all y A)) (all y (all x A)))
  | five (x A) : Stable ι b (imp (neg (all x A)) (all x (neg (all x A))))
  | ax12 (x y A) : Stable ι b (imp (eq x y) (imp (all y A) (all x (imp (eq x y) A))))
  | bd (x y A) (h : x ≠ y) : Stable ι b (iff (Form.bd x y A) (all x (imp (atom (.le x y)) A)))


theorem Stable.ordinary (h : Stable ι b A) : Uniform ι b A := by
  induction h with
  | fixed h =>
    apply Uniform.ofAx
    intro f
    rw [inst,subst_embed,embed_empty]
    exact h
  | mp _ _ hi ha => exact hi.mp ha
  | gen x _ ih => exact ih.gen x
  | k => exact .ofAx fun _ => .k _ _
  | s => exact .ofAx fun _ => .s _ _ _
  | cl => exact .ofAx fun _ => .cl _ _
  | iL => exact .ofAx fun _ => .iL _ _
  | iR => exact .ofAx fun _ => .iR _ _
  | iI => exact .ofAx fun _ => .iI _ _
  | dist => exact .ofAx fun _ => .dist _ _ _
  | t => exact .ofAx fun _ => .t _ _
  | four => exact .ofAx fun _ => .four _ _
  | comm => exact .ofAx fun _ => .comm _ _ _
  | five => exact .ofAx fun _ => .five _ _
  | ax12 => exact .ofAx fun _ => .ax12 _ _ _
  | bd _ _ _ h => exact .ofAx fun _ => .bd _ _ _ h

theorem Stable.core (ι : Fm → Bool) (b : List Fm) (P : Type) : HProp.Core (@Stable P ι b) where
  k _ _ := .k _ _
  s _ _ _ := .s _ _ _
  mp h ha := h.mp ha
  cl _ _ := .cl _ _

theorem Stable.fragment (h : (fol P).Derives A) : Stable ι b A := by
  induction h with
  | mp _ _ ih jh => exact ih.mp jh
  | gen x _ ih => exact ih.gen x
  | k => exact (Stable.core ι b P).k _ _
  | s => exact (Stable.core ι b P).s _ _ _
  | cp => exact (Stable.core ι b P).cp _ _
  | absurd => exact (Stable.core ι b P).absurd _ _
  | casesImp => exact (Stable.core ι b P).casesImp _ _ _
  | dist => exact .dist _ _ _
  | t => exact .t _ _
  | four => exact .four _ _
  | five => exact .five _ _
  | comm => exact .comm _ _ _
  | eqSymm => exact Stable.fixed (.eqSymm _ _)
  | eqTrans => exact Stable.fixed (.eqTrans _ _ _)
  | ax12 => exact .ax12 _ _ _
  | @eqVac w x y hx hy => exact Stable.fixed (.atomVac (.eq x y) w (by simp [Atom.vars,hx,hy]))


variable {W : List Nat} {v : Nat}

theorem Ax.stable (h : Ax ι b P A) (hc : Covers W v A) :
    Stable ι b (A.subst (pass W v)) := by
  cases h with
  | holeVac i x w hw =>
    exact Stable.fragment ((fol P).slot_vac W v (hole i v) x hw
      (hc w (by simp [Form.vars])))
  | holeCong i x y =>
    exact Stable.fragment ((fol P).slot_congr W v (hole i v) x y
      (hc y (by simp [Form.vars])))
  | basic a h =>
    rw [subst_embed]
    exact Stable.fixed (by simpa using (Ax.basic (admitInd := ι) (P := Empty) a h))
  | ind a hb hw hf =>
    rw [subst_embed]
    exact Stable.fixed (by simpa using (Ax.ind (admitInd := ι) (P := Empty) (b := b) a hb hw hf))
  | den x y h => exact Stable.fixed (.den x y h)
  | congr c x y => exact Stable.fixed (.congr c x y)
  | atomVac a x h => exact Stable.fixed (.atomVac a x h)
  | bd x y a h => exact .bd x y _ h
  | k => exact .k _ _
  | s => exact .s _ _ _
  | cl => exact .cl _ _
  | iL => exact .iL _ _
  | iR => exact .iR _ _
  | iI => exact .iI _ _
  | dist => exact .dist _ _ _
  | t => exact .t _ _
  | four => exact .four _ _
  | five => exact .five _ _
  | comm => exact .comm _ _ _
  | eqRefl => exact Stable.fixed (.eqRefl _)
  | eqSymm => exact Stable.fixed (.eqSymm _ _)
  | eqTrans => exact Stable.fixed (.eqTrans _ _ _)
  | ax12 => exact .ax12 _ _ _

theorem stable_lines {p : List (Form P)} (d : Derivation (H ι b P) [] p)
    (hc : ∀ a ∈ p, Covers W v a) : ∀ a ∈ p, Stable ι b (a.subst (pass W v)) := by
  induction d with
  | nil => simp
  | @snoc r a d s ih =>
    have prev := ih (fun z hz => hc z (List.mem_append_left _ hz))
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact prev _ h
    have hz' : z = a := by simpa using h
    subst z
    rw [List.nil_append] at s
    have cov := hc a (by simp)
    cases s with
    | ax ha => exact Ax.stable ha cov
    | mp ha hab => exact (Stable.mp (prev _ hab) (prev _ ha))
    | gen x ha => exact (prev _ ha).gen x

theorem stable_template (h : Provable ι b A) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
      Stable ι b (A.subst (pass W v)) := by
  obtain ⟨p,d⟩ := h
  refine ⟨(p ++ [A]).flatMap Form.vars, fun W hw => ?_⟩
  have cov : ∀ a ∈ p ++ [A], Covers W v a := by
    intro a ha x hx
    by_cases e : x = v
    · exact Or.inl e
    · exact Or.inr (hw x (List.mem_flatMap.mpr ⟨a, ha, hx⟩) e)
  exact stable_lines d cov A (by simp)

variable {w : Nat}
namespace Stable

theorem modal (ι : Fm → Bool) (b : List Fm) (P : Type) : HProp.Modal (@Stable P ι b) where
  toCore := Stable.core ι b P
  gen x _ h := Stable.gen x h
  dist _ _ _ := .dist _ _ _
  t _ _ := .t _ _
  four _ _ := .four _ _
  comm _ _ _ := .comm _ _ _
  five _ _ := .five _ _
  iL _ _ := .iL _ _
  iR _ _ := .iR _ _
  iI _ _ := .iI _ _
  atomVac a x h := Stable.fixed (.atomVac a x h)
  bd x y _ h := .bd x y _ h

theorem iff_of_imp (h : Stable ι b (A.imp B)) (g : Stable ι b (B.imp A)) :
    Stable ι b (A.iff B) :=
  (((modal ι b P).iI A B).mp h).mp g

/-- The only freshness test is on the fixed context before substitution. -/
theorem pass_vac (v : Nat) (hw : w ∈ W) (ha : A.WF) (hf : A.Fresh w) :
    Stable ι b ((A.subst (pass W v)).imp (.all w (A.subst (pass W v)))) :=
  (modal ι b P).vac_subst (pass W v) ha hf
    (fun i x hx => Stable.fragment
      ((fol P).slot_vac W v (.hole i v) x hx (Or.inr hw)))

theorem wrap_of_vac (A : Form P) (W : List Nat)
    (h : ∀ x ∈ W, Stable ι b (A.imp (.all x A))) :
    Stable ι b (A.imp ((fol P).prefix W A)) := by
  induction W with
  | nil => exact (core ι b P).identity A
  | cons x xs ih =>
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact (core ι b P).chain (h x (List.mem_cons_self ..)) ((modal ι b P).allMono hs x)

theorem rewrap (v : Nat) (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    Stable ι b ((A.subst (pass W v)).imp ((fol P).prefix W (A.subst (pass W v)))) :=
  wrap_of_vac _ W (fun x hx => pass_vac v hx ha (hf x hx))

theorem unwrap (A : Form P) (W : List Nat) :
    Stable ι b (((fol P).prefix W A).imp A) :=
  fragment ((fol P).prefix_elim W A)

theorem rewrap_iff (v : Nat) (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    Stable ι b ((A.subst (pass W v)).iff ((fol P).prefix W (A.subst (pass W v)))) :=
  iff_of_imp (rewrap v ha hf) (unwrap _ W)

/-- Transport through the guard without making a substitution in the body. -/
theorem atVar_mono (h : Stable ι b (A.imp B)) (v t : Nat) :
    Stable ι b (((fol P).atVar v A t).imp ((fol P).atVar v B t)) := by
  unfold Logic.atVar
  split
  · exact h
  · exact (modal ι b P).allMono ((core ι b P).post h (Form.eq v t)) v

theorem rewrap_at (v t : Nat) (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    Stable ι b (((fol P).atVar v (A.subst (pass W v)) t).iff
      ((fol P).slot W v (A.subst (pass W v)) t)) :=
  iff_of_imp ((rewrap v ha hf).atVar_mono v t) ((unwrap _ W).atVar_mono v t)

end Stable

variable {R : Type}
theorem Stable.rewrap_context (v : Nat) (outer : Form R) (houter : outer.WF)
    (inner : R → Form P) (hwf : ∀ i, (inner i).WF)
    (hf : ∀ i x, x ∈ W → (inner i).Fresh x) :
    Stable ι b ((outer.subst (fun i => (fol P).atVar v ((inner i).subst (pass W v)))).iff
      (outer.subst (fun i => (fol P).slot W v ((inner i).subst (pass W v))))) :=
  (Stable.modal ι b P).congr_subst outer houter _ _
    (fun i t => Stable.rewrap_at v t (hwf i) (hf i))


/-- Literal proof templates with a linear bound in the maximum printed
    size of the inserted bodies. -/
theorem template_linear (h : Provable ι b A) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
    ∃ k, ∀ n (f : P → Fm), (∀ i, (f i).len ≤ n) →
      Block (H ι b Empty) weight [] (A.subst (fun i x => (fol Empty).slot W v (f i) x))
        (k * (n+1)) := by
  obtain ⟨names,hs⟩ := stable_template h v
  refine ⟨names,fun W hw => ?_⟩
  obtain ⟨k,hk⟩ := (hs W hw).ordinary.linear
  exact ⟨k,fun n f hf => by rw [← inst_pass]; exact hk n f hf⟩

/-- The arithmetic reduct of every admissible model must validate the
    template with arbitrary interpretations of its auxiliary predicates. -/
theorem semantic_template [Aux.Index P] (hb : ∀ z ∈ b, z.WF) (hw : A.WF)
    (sem : ∀ {D : Type} [Nonempty D] (M : Semantics.Str D), M.Models b →
      Induction ι M → ∀ (U : P → D → Prop) (σ : Semantics.Val D), Aux.sat M U σ A)
    (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
      Stable ι b (A.subst (pass W v)) :=
  stable_template (complete_aux hb hw sem) v


/-- The constant depends on the fixed formula and variable conventions.
    The bodies need only satisfy the length bound. -/
theorem rewrap_linear (ι : Fm → Bool) (b : List Fm) (W : List Nat) (v : Nat) (A : Form P)
    (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    ∃ k, ∀ n (f : P → Fm), (∀ i, (f i).len ≤ n) →
      let body := A.subst (fun i x => (fol Empty).slot W v (f i) x)
      Block (H ι b Empty) weight [] (body.iff ((fol Empty).prefix W body)) (k * (n+1)) := by
  obtain ⟨k, hk⟩ := (Stable.rewrap_iff (ι := ι) (b := b) v ha hf).ordinary.linear
  refine ⟨k, fun n f h => ?_⟩
  have he := hk n f h
  change Block _ _ _ ((inst f _).iff (inst f ((fol P).prefix W _))) _ at he
  rw [inst_prefix, inst_pass] at he
  exact he

/-- The cost bound also applies at a non-distinguished argument of
    the predicate, including the external equality guard. -/
theorem rewrap_at_linear (ι : Fm → Bool) (b : List Fm) (W : List Nat) (v t : Nat) (A : Form P)
    (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    ∃ k, ∀ n (f : P → Fm), (∀ i, (f i).len ≤ n) →
      let body := A.subst (fun i x => (fol Empty).slot W v (f i) x)
      Block (H ι b Empty) weight []
        (((fol Empty).atVar v body t).iff ((fol Empty).slot W v body t)) (k * (n+1)) := by
  obtain ⟨k, hk⟩ := (Stable.rewrap_at (ι := ι) (b := b) v t ha hf).ordinary.linear
  refine ⟨k, fun n f h => ?_⟩
  have he := hk n f h
  change Block _ _ _ ((inst f ((fol P).atVar v _ t)).iff
    (inst f ((fol P).atVar v ((fol P).prefix W _) t))) _ at he
  rw [inst_atVar, inst_atVar, inst_prefix, inst_pass] at he
  exact he


end SIT.FragCalc
