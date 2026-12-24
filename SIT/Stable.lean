import SIT.Rewrap

/-!
# Fixed proofs with opaque formula leaves

This judgement records only fixed original axiom instances and applications
of the original logical schemes, MP and generalization. Its opaque leaves
are metavariables for literal bodies. No axiom about a leaf is available.
The representation retains the justification of each line, which is needed
to print the proof at nonstandard words.
-/
namespace SIT
open Form Replay

inductive Stable {P : Type} (b : List Fm) : Form P → Prop where
  | fixed {a : Fm} (h : Ax b Empty a) : Stable b a.embed
  | mp {a c} (hi : Stable b (imp a c)) (ha : Stable b a) : Stable b c
  | gen (x : Nat) {a} (ha : Stable b a) : Stable b (all x a)
  | k (A B) : Stable b (imp A (imp B A))
  | s (A B C) : Stable b (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))
  | cl (A B) : Stable b (imp (imp (neg A) (neg B)) (imp B A))
  | iL (A B) : Stable b (imp (iff A B) (imp A B))
  | iR (A B) : Stable b (imp (iff A B) (imp B A))
  | iI (A B) : Stable b (imp (imp A B) (imp (imp B A) (iff A B)))
  | dist (x A B) : Stable b (imp (all x (imp A B)) (imp (all x A) (all x B)))
  | t (x A) : Stable b (imp (all x A) A)
  | four (x A) : Stable b (imp (all x A) (all x (all x A)))
  | comm (x y A) : Stable b (imp (all x (all y A)) (all y (all x A)))
  | five (x A) : Stable b (imp (neg (all x A)) (all x (neg (all x A))))
  | ax12 (x y A) : Stable b (imp (eq x y) (imp (all y A) (all x (imp (eq x y) A))))
  | bd (x y A) (h : x ≠ y) : Stable b (iff (Form.bd x y A) (all x (imp (atom (.le x y)) A)))

variable {P : Type} {b : List Fm} {A B : Form P}

theorem Stable.ordinary (h : Stable b A) : Uniform b A := by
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

theorem Stable.core (b : List Fm) (P : Type) : HProp.Core (@Stable P b) where
  k _ _ := .k _ _
  s _ _ _ := .s _ _ _
  mp h ha := h.mp ha
  cl _ _ := .cl _ _

theorem Stable.fragment (h : (fol P).Derives A) : Stable b A := by
  induction h with
  | mp _ _ ih jh => exact ih.mp jh
  | gen x _ ih => exact ih.gen x
  | k => exact (Stable.core b P).k _ _
  | s => exact (Stable.core b P).s _ _ _
  | cp => exact (Stable.core b P).cp _ _
  | absurd => exact (Stable.core b P).absurd _ _
  | casesImp => exact (Stable.core b P).casesImp _ _ _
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

theorem Ax.stable (h : Ax b P A) (hc : Covers W v A) :
    Stable b (A.subst (pass W v)) := by
  cases h with
  | holeVac i x w hw =>
    exact Stable.fragment ((fol P).slot_vac W v (hole i v) x hw
      (hc w (by simp [Form.vars])))
  | holeCong i x y =>
    exact Stable.fragment ((fol P).slot_congr W v (hole i v) x y
      (hc y (by simp [Form.vars])))
  | basic a h =>
    rw [subst_embed]
    exact Stable.fixed (by simpa using (Ax.basic (P := Empty) a h))
  | ind a hb hf =>
    rw [subst_embed]
    exact Stable.fixed (by simpa using (Ax.ind (P := Empty) (b := b) a hb hf))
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

theorem stable_lines {p : List (Form P)} (d : Derivation (H b P) [] p)
    (hc : ∀ a ∈ p, Covers W v a) : ∀ a ∈ p, Stable b (a.subst (pass W v)) := by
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

theorem stable_template (h : Provable b A) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
      Stable b (A.subst (pass W v)) := by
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

theorem modal (b : List Fm) (P : Type) : HProp.Modal (@Stable P b) where
  toCore := Stable.core b P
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

theorem iff_of_imp (h : Stable b (A.imp B)) (g : Stable b (B.imp A)) :
    Stable b (A.iff B) :=
  (((modal b P).iI A B).mp h).mp g

/-- The only freshness test is on the fixed context before substitution. -/
theorem pass_vac (v : Nat) (hw : w ∈ W) (ha : A.WF) (hf : A.Fresh w) :
    Stable b ((A.subst (pass W v)).imp (.all w (A.subst (pass W v)))) :=
  (modal b P).vac_subst (pass W v) ha hf
    (fun i x hx => Stable.fragment
      ((fol P).slot_vac W v (.hole i v) x hx (Or.inr hw)))

theorem wrap_of_vac (A : Form P) (W : List Nat)
    (h : ∀ x ∈ W, Stable b (A.imp (.all x A))) :
    Stable b (A.imp ((fol P).prefix W A)) := by
  induction W with
  | nil => exact (core b P).identity A
  | cons x xs ih =>
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact (core b P).chain (h x (List.mem_cons_self ..)) ((modal b P).allMono hs x)

theorem rewrap (v : Nat) (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    Stable b ((A.subst (pass W v)).imp ((fol P).prefix W (A.subst (pass W v)))) :=
  wrap_of_vac _ W (fun x hx => pass_vac v hx ha (hf x hx))

theorem unwrap (A : Form P) (W : List Nat) :
    Stable b (((fol P).prefix W A).imp A) :=
  fragment ((fol P).prefix_elim W A)

theorem rewrap_iff (v : Nat) (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    Stable b ((A.subst (pass W v)).iff ((fol P).prefix W (A.subst (pass W v)))) :=
  iff_of_imp (rewrap v ha hf) (unwrap _ W)

/-- Transport through the guard without making a substitution in the body. -/
theorem atVar_mono (h : Stable b (A.imp B)) (v t : Nat) :
    Stable b (((fol P).atVar v A t).imp ((fol P).atVar v B t)) := by
  unfold Logic.atVar
  split
  · exact h
  · exact (modal b P).allMono ((core b P).post h (Form.eq v t)) v

theorem rewrap_at (v t : Nat) (ha : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    Stable b (((fol P).atVar v (A.subst (pass W v)) t).iff
      ((fol P).slot W v (A.subst (pass W v)) t)) :=
  iff_of_imp ((rewrap v ha hf).atVar_mono v t) ((unwrap _ W).atVar_mono v t)

end Stable

variable {R : Type}
theorem Stable.rewrap_context (v : Nat) (outer : Form R) (houter : outer.WF)
    (inner : R → Form P) (hwf : ∀ i, (inner i).WF)
    (hf : ∀ i x, x ∈ W → (inner i).Fresh x) :
    Stable b ((outer.subst (fun i => (fol P).atVar v ((inner i).subst (pass W v)))).iff
      (outer.subst (fun i => (fol P).slot W v ((inner i).subst (pass W v))))) :=
  (Stable.modal b P).congr_subst outer houter _ _
    (fun i t => Stable.rewrap_at v t (hwf i) (hf i))

end SIT
