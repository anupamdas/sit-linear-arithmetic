import SIT.Validity

/-!
# Interpreting auxiliary unary predicate letters

The extra predicates have arbitrary interpretations. The arithmetic
structure, its base axioms and the induction scheme concern only the
original signature. Embedding derivations requires no new axiom.
-/
namespace SIT.Aux
open Semantics Form

variable {P D : Type}

def sat (M : Str D) (U : P → D → Prop) (σ : Val D) : Form P → Prop
  | .atom a => M.atomic σ a
  | .hole i x => U i (σ x)
  | .imp a b => sat M U σ a → sat M U σ b
  | .neg a => ¬ sat M U σ a
  | .iff a b => sat M U σ a ↔ sat M U σ b
  | .all x a => ∀ n, sat M U (set σ x n) a
  | .bd x y a => ∀ n, M.le n (set σ x n y) → sat M U (set σ x n) a

@[simp] theorem sat_embed (M : Str D) (U : P → D → Prop) (σ : Val D) (a : Fm) :
    sat M U σ a.embed ↔ M.sat σ a := by
  unfold embed
  induction a generalizing σ with
  | hole i => cases i
  | _ => simp_all [subst,sat,Str.sat]

@[simp] theorem sat_conj (M : Str D) (U : P → D → Prop) (σ : Val D) (a b : Form P) :
    sat M U σ (conj a b) ↔ sat M U σ a ∧ sat M U σ b := by
  classical
  simp [sat,conj]

@[simp] theorem sat_ex (M : Str D) (U : P → D → Prop) (σ : Val D) (x : Nat) (a : Form P) :
    sat M U σ (ex x a) ↔ ∃ n, sat M U (set σ x n) a := by
  classical
  simp [sat,ex]

@[simp] theorem wf_embed (a : Fm) : (a.embed : Form P).WF ↔ a.WF := by
  unfold embed
  induction a with
  | hole i => cases i
  | _ => simp_all [subst,WF]

variable {b : List Fm} {A : Fm}

theorem embed_ax (h : Ax b Empty A) : Ax b P A.embed := by
  cases h with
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
  | eqRefl => exact .eqRefl _
  | eqSymm => exact .eqSymm _ _
  | eqTrans => exact .eqTrans _ _ _
  | den _ _ h => exact .den _ _ h
  | ax12 => exact .ax12 _ _ _
  | congr c => exact .congr c _ _
  | holeCong i | holeVac i => cases i
  | atomVac _ _ h => exact .atomVac _ _ h
  | bd _ _ _ h => exact .bd _ _ _ h
  | basic a h => rw [embed_empty]; exact .basic a h
  | ind a h g => rw [embed_empty]; exact .ind a h g

theorem embed_proof (h : Provable b A) : Provable b (A.embed : Form P) := by
  have all_lines {p : List Fm} (d : Replay.Derivation (H b Empty) [] p) :
      ∀ a ∈ p, Provable b (a.embed : Form P) := by
    induction d with
    | nil => simp
    | @snoc p a d s ih =>
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact ih z hz
      cases List.mem_singleton.mp hz
      rw [List.nil_append] at s
      cases s with
      | ax ha => exact Provable.ax (embed_ax ha)
      | mp ha hi => exact (ih _ hi).mp (ih _ ha)
      | gen i ha => exact (ih _ ha).gen i
  obtain ⟨p,d⟩ := h
  exact all_lines d A (by simp)

end SIT.Aux
