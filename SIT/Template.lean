import SIT.Uniform
import SIT.Classical

namespace SIT
open Form Replay
variable {P : Type} {b : List Fm} {A B : Form P}

theorem Uniform.core (b : List Fm) (P : Type) : HProp.Core (@Uniform P b) where
  k _ _ := .ofAx fun _ => .k _ _
  s _ _ _ := .ofAx fun _ => .s _ _ _
  mp h ha := h.mp ha
  cl _ _ := .ofAx fun _ => .cl _ _

theorem Uniform.fragment (h : (fol P).Derives A) : Uniform b A := by
  induction h with
  | mp _ _ ih jh => exact ih.mp jh
  | gen x _ ih => exact ih.gen x
  | k => exact (Uniform.core b P).k _ _
  | s => exact (Uniform.core b P).s _ _ _
  | cp => exact (Uniform.core b P).cp _ _
  | absurd => exact (Uniform.core b P).absurd _ _
  | casesImp => exact (Uniform.core b P).casesImp _ _ _
  | dist => exact .ofAx fun _ => .dist _ _ _
  | t => exact .ofAx fun _ => .t _ _
  | four => exact .ofAx fun _ => .four _ _
  | five => exact .ofAx fun _ => .five _ _
  | comm => exact .ofAx fun _ => .comm _ _ _
  | eqSymm => exact .ofAx fun _ => .eqSymm _ _
  | eqTrans => exact .ofAx fun _ => .eqTrans _ _ _
  | ax12 => exact .ofAx fun _ => .ax12 _ _ _
  | @eqVac w x y hx hy => exact .ofAx fun _ => .atomVac (.eq x y) w (by simp [Atom.vars,hx,hy])

/-- Encode the fixed part of the replacement, leaving one marked occurrence
    for the actual body. -/
def pass (W : List Nat) (v : Nat) (i : P) (x : Nat) : Form P :=
  (fol P).slot W v (hole i v) x

/-- Every variable used in the template, except the distinguished one, is
    covered. There is no constraint on bound variables of replacements. -/
def Covers (W : List Nat) (v : Nat) (a : Form P) : Prop :=
  ∀ x ∈ a.vars, x = v ∨ x ∈ W

variable {W : List Nat} {v : Nat}

theorem Ax.translate (h : Ax b P A) (hc : Covers W v A) :
    Uniform b (A.subst (pass W v)) := by
  cases h with
  | holeVac i x w hw =>
    exact Uniform.fragment ((fol P).slot_vac W v (hole i v) x hw
      (hc w (by simp [Form.vars])))
  | holeCong i x y =>
    exact Uniform.fragment ((fol P).slot_congr W v (hole i v) x y
      (hc y (by simp [Form.vars])))
  | basic a h =>
    apply Uniform.ofAx
    intro f
    unfold inst
    rw [subst_embed, subst_embed]
    exact .basic a h
  | ind a hb hf =>
    apply Uniform.ofAx
    intro f
    unfold inst
    rw [subst_embed, subst_embed]
    exact .ind a hb hf
  | den x y h => exact .ofAx fun _ => .den x y h
  | congr c x y => exact .ofAx fun _ => .congr c x y
  | atomVac a x h => exact .ofAx fun _ => .atomVac a x h
  | bd x y a h => exact .ofAx fun _ => .bd x y _ h
  | k => exact .ofAx fun _ => .k _ _
  | s => exact .ofAx fun _ => .s _ _ _
  | cl => exact .ofAx fun _ => .cl _ _
  | iL => exact .ofAx fun _ => .iL _ _
  | iR => exact .ofAx fun _ => .iR _ _
  | iI => exact .ofAx fun _ => .iI _ _
  | dist => exact .ofAx fun _ => .dist _ _ _
  | t => exact .ofAx fun _ => .t _ _
  | four => exact .ofAx fun _ => .four _ _
  | five => exact .ofAx fun _ => .five _ _
  | comm => exact .ofAx fun _ => .comm _ _ _
  | eqRefl => exact .ofAx fun _ => .eqRefl _
  | eqSymm => exact .ofAx fun _ => .eqSymm _ _
  | eqTrans => exact .ofAx fun _ => .eqTrans _ _ _
  | ax12 => exact .ofAx fun _ => .ax12 _ _ _

theorem translate_lines {p : List (Form P)} (d : Derivation (H b P) [] p)
    (hc : ∀ a ∈ p, Covers W v a) : ∀ a ∈ p, Uniform b (a.subst (pass W v)) := by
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
    | ax ha => exact Ax.translate ha cov
    | mp ha hab => exact (Uniform.mp (prev _ hab) (prev _ ha))
    | gen x ha => exact (prev _ ha).gen x

theorem inst_prefix (W : List Nat) (f : P → Fm) (A : Form P) :
    inst f ((fol P).prefix W A) = (fol Empty).prefix W (inst f A) := by
  induction W with
  | nil => rfl
  | cons x xs ih => exact congrArg (Form.all x) ih

theorem inst_pass (W : List Nat) (v : Nat) (f : P → Fm) (A : Form P) :
    inst f (A.subst (pass W v)) =
      A.subst (fun i x => (fol Empty).slot W v (f i) x) := by
  induction A with
  | hole i x =>
    simp only [pass, subst, Logic.slot, Logic.atVar]
    split
    · exact inst_prefix W f (hole i v)
    · exact congrArg (fun a => all v (imp (Form.eq v x) a)) (inst_prefix W f (hole i v))
  | _ => simp_all [inst, subst]

/-- Choose the variables from the original proof. Any larger list W also
    works. The multiplicative constant may depend on W and the fixed proof,
    but never on the inserted formulas. -/
theorem template_linear (h : Provable b A) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
    ∃ k, ∀ n (f : P → Fm), (∀ i, (f i).len ≤ n) →
      Block (H b Empty) weight [] (A.subst (fun i x => (fol Empty).slot W v (f i) x))
        (k * (n+1)) := by
  obtain ⟨p,d⟩ := h
  refine ⟨(p ++ [A]).flatMap Form.vars, fun W hw => ?_⟩
  have cov : ∀ a ∈ p ++ [A], Covers W v a := by
    intro a ha x hx
    by_cases e : x = v
    · exact Or.inl e
    · exact Or.inr (hw x (List.mem_flatMap.mpr ⟨a, ha, hx⟩) e)
  obtain ⟨k, hk⟩ := (translate_lines d cov A (by simp)).linear
  exact ⟨k, fun n f hf => by rw [← inst_pass]; exact hk n f hf⟩

end SIT
