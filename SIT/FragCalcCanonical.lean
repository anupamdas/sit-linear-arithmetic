import SIT.FragCalcFrame
import SIT.FragCalcSound

/-!
# Completeness for the calculus with selected induction instances

The underlying list of closed or open arithmetic axioms is arbitrary
and consists of well-formed formulas. The construction allows a countable
family of auxiliary unary letters in logical steps, while all induction
matrices are in the original arithmetic language.
-/
namespace SIT.FragCalc
open Semantics Form
open Aux (Index sat sat_embed wf_embed)
variable {ι : Fm → Bool} {P D : Type} {M : Str D}
variable {b : List Fm} {A : Fm}

theorem embed_ax (h : Ax ι b Empty A) : Ax ι b P A.embed := by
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
  | ind a h w g => rw [embed_empty]; exact .ind a h w g

theorem embed_proof (h : Provable ι b A) : Provable ι b (A.embed : Form P) := by
  have all_lines {p : List Fm} (d : Replay.Derivation (H ι b Empty) [] p) :
      ∀ a ∈ p, Provable ι b (a.embed : Form P) := by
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


section Validity
variable {σ : Val D}
private theorem close_provable (L : List Nat) {a : Fm} (hw : a.WF) (ha : Provable ι b a) :
    (L.foldr Form.all a).WF ∧ Provable ι b (L.foldr Form.all a) := by
  induction L with
  | nil => exact ⟨hw, ha⟩
  | cons x xs ih => exact ⟨ih.1, ih.2.gen x⟩

private theorem specialize_all (L : List Nat) (a : Fm) (τ : Val D)
    (h : M.sat σ (L.foldr Form.all a))
    (agree : ∀ i, i ∉ L → ¬ a.Fresh i → σ i = τ i) :
    M.sat τ a := by
  induction L generalizing σ with
  | nil => exact (M.sat_free a (fun i => agree i (by simp))).mp h
  | cons x xs ih =>
    apply ih (σ := set σ x (τ x)) (h (τ x))
    intro i hi hf
    by_cases e : i = x
    · simp [e]
    · rw [set_other e]
      exact agree i (by simp [e,hi]) hf

theorem valid_of_world
    (truth : ∀ a : Fm, a.WF → Provable ι b a → M.sat σ a)
    (a : Fm) (hw : a.WF) (ha : Provable ι b a) : M.Valid a := by
  obtain ⟨hw',ha'⟩ := close_provable a.vars hw ha
  intro τ
  apply specialize_all a.vars a τ (truth _ hw' ha')
  intro i hi hf
  exact (hf (fresh_of_not_mem_vars hi)).elim


theorem induction_of_world
    (truth : ∀ a : Fm, a.WF → Provable ι b a → M.sat σ a) : Induction ι M := by
  intro a hb hw hf
  apply valid_of_world truth
  · simp [inductionAx, conj, Form.eq, WF, hw]
  · simpa only [embed_empty] using
      (Provable.ax (ι := ι) (P := Empty) (b := b) (.ind a hb hw hf))

theorem base_of_world (good : ∀ a ∈ b, a.WF)
    (truth : ∀ a : Fm, a.WF → Provable ι b a → M.sat σ a) : M.Models b := by
  intro a ha
  apply valid_of_world truth a (good a ha)
  simpa only [embed_empty] using (Provable.ax (ι := ι) (P := Empty) (.basic a ha))

end Validity
namespace Frame
variable {w u : World P ι b} {x y : Nat}
    {U : P → D → Prop} {σ : Val D}

structure Matches (M : Str D) (U : P → D → Prop) (σ : Val D) (w : World P ι b) : Prop where
  atom : ∀ a, w.holds (.atom a) ↔ M.atomic σ a
  hole : ∀ i j, w.holds (.hole i j) ↔ U i (σ j)
  onto : ∀ d, ∃ i, σ i = d

def World.row (w : World P ι b) (i j : Nat) := w.holds (Form.eq i j)
def World.Dom (w : World P ι b) := { f : Nat → Prop // ∃ i, w.row i = f }
def World.name (w : World P ι b) (i : Nat) : w.Dom := ⟨w.row i, i, rfl⟩

instance (w : World P ι b) : Nonempty w.Dom := ⟨w.name 0⟩

theorem World.eq_name (w : World P ι b) (i j : Nat) :
    w.holds (Form.eq i j) ↔ w.name i = w.name j := by
  constructor
  · intro h
    apply Subtype.ext
    funext k
    apply propext
    have hs := w.mp (w.ax (.eqSymm _ _)) h
    exact ⟨fun hk => w.mp (w.mp (w.ax (.eqTrans _ _ _)) hs) hk,
      fun hk => w.mp (w.mp (w.ax (.eqTrans _ _ _)) h) hk⟩
  · intro h
    have h' := congrArg (fun z : w.Dom => z.val j) h
    exact Eq.mpr h' (w.ax (.eqRefl j))

noncomputable def World.rep (w : World P ι b) (d : w.Dom) : Nat :=
  Classical.choose d.property

theorem World.rep_eq (w : World P ι b) (d : w.Dom) : w.name (w.rep d) = d :=
  Subtype.ext (Classical.choose_spec d.property)

noncomputable def World.model (w : World P ι b) : Str w.Dom where
  zero d := w.holds (.atom (.zero (w.rep d)))
  succ d e := w.holds (.atom (.succ (w.rep d) (w.rep e)))
  add d e f := w.holds (.atom (.add (w.rep d) (w.rep e) (w.rep f)))
  mul d e f := w.holds (.atom (.mul (w.rep d) (w.rep e) (w.rep f)))
  le d e := w.holds (.atom (.le (w.rep d) (w.rep e)))

noncomputable def World.interp (w : World P ι b) (i : P) (d : w.Dom) : Prop :=
  w.holds (.hole i (w.rep d))

theorem World.hole_iff (w : World P ι b) (i : P) {x y : Nat} (h : w.holds (Form.eq x y)) :
    w.holds (.hole i x) ↔ w.holds (.hole i y) :=
  ⟨fun f => w.mp (w.mp (w.ax (.holeCong i x y)) h) f,
   fun f => w.mp (w.mp (w.ax (.holeCong i y x)) (w.mp (w.ax (.eqSymm x y)) h)) f⟩

theorem World.matches_model (w : World P ι b) : Matches w.model w.interp w.name w := by
  refine ⟨fun a => ?_, fun i j => w.hole_iff i ((w.eq_name j _).mpr
    (w.rep_eq (w.name j)).symm), fun d => ⟨w.rep d,w.rep_eq d⟩⟩
  have h := (w.rename_iff a (fun i => w.rep (w.name i))
    (fun i => (w.eq_name i _).mpr (w.rep_eq (w.name i)).symm)).symm
  cases a with
  | eq i j => exact w.eq_name i j
  | _ => exact h

variable [Index P]

theorem Matches.spare (m : Matches M U σ w) (h : Rich w) (d : D) (x : Nat) :
    ∃ y, x ≠ y ∧ σ y = d := by
  obtain ⟨i,hi⟩ := m.onto d
  obtain ⟨y,hy,e⟩ := h.aliases i [x]
  have he : σ i = σ y := (m.atom (.eq i y)).mp e
  exact ⟨y,fun eq => hy (by simp [eq]),he.symm.trans hi⟩

theorem Matches.update (m : Matches M U σ w) (h : Rich w)
    (r : Rel x w u) (hne : x ≠ y) (e : u.holds (Form.eq x y)) :
    Matches M U (set σ x (σ y)) u := by
  constructor
  · intro a
    let f := fun i => if i = x then y else i
    have hf (i : Nat) : u.holds (Form.eq i (f i)) := by
      by_cases hi : i = x
      · simpa [f,hi] using e
      · simpa [f,hi] using u.ax (.eqRefl i)
    have fresh : (Form.atom (rename f a) : Form P).Fresh x := by
      change x ∉ (rename f a).vars
      rw [vars_rename]
      intro hx
      obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
      simp only [f] at hi
      split at hi
      · exact hne hi.symm
      · contradiction
    have hset : (fun i => σ (f i)) = set σ x (σ y) := by
      funext i
      unfold f Semantics.set
      split <;> rfl
    rw [← u.rename_iff a f hf, ← r.preserve (by trivial) fresh, m.atom, atomic_rename, hset]
  · intro i j
    by_cases eq : j = x
    · subst j
      rw [set_self,u.hole_iff i e,← r.preserve (a := .hole i y) trivial hne,m.hole]
    · rw [set_other eq,← r.preserve (a := .hole i j) trivial (Ne.symm eq),m.hole]
  · intro d
    obtain ⟨i,hi,he⟩ := m.spare h d x
    exact ⟨i,by simp [hi.symm,he]⟩

theorem Matches.quantifier (m : Matches M U σ w) (h : Rich w)
    (i : Nat) (a : Form P) (hw : a.WF) (Q : Val D → Prop)
    (ih : ∀ {τ : Val D} {v : World P ι b}, Matches M U τ v → Rich v → (v.holds a ↔ Q τ)) :
    w.holds (.all i a) ↔ ∀ d, Q (set σ i d) := by
  constructor
  · intro ha d
    obtain ⟨j,hn,rfl⟩ := m.spare h d i
    obtain ⟨v,r,hv⟩ := (w.ex_iff _ _).mp (w.ax (.den i j hn))
    exact (ih (m.update h r hn hv) (h.update r hn hv)).mp (r _ ha)
  · intro hs
    apply Classical.byContradiction
    intro hn
    have hex : w.holds (ex i (neg a)) := by
      rw [w.ex_iff]
      have hu := (not_congr (w.all_iff i a)).mp hn
      obtain ⟨v,hv⟩ := Classical.not_forall.mp hu
      have ⟨r,hno⟩ := Classical.not_imp.mp hv
      exact ⟨v,r,(v.neg _).mpr hno⟩
    obtain ⟨j,hj,he⟩ := h i (neg a) hw hex [i]
    obtain ⟨v,r,hv⟩ := (w.ex_iff _ _).mp he
    obtain ⟨e,hno⟩ := (v.conj_iff _ _).mp hv
    have ne : i ≠ j := fun hij => hj (by simp [hij])
    exact (v.neg _).mp hno ((ih (m.update h r ne e) (h.update r ne e)).mpr (hs _))

theorem Matches.truth (m : Matches M U σ w) (h : Rich w)
    (a : Form P) (ha : a.WF) : w.holds a ↔ sat M U σ a := by
  induction a generalizing w σ with
  | atom a => exact m.atom a
  | hole i j => exact m.hole i j
  | imp a c ia ic =>
    rw [w.imp, sat, ia m h ha.1, ic m h ha.2]
  | neg a ia =>
    rw [w.neg, sat, ia m h ha]
  | iff a c ia ic =>
    rw [w.iff_iff, sat, ia m h ha.1, ic m h ha.2]
  | all i a ia =>
    exact m.quantifier h i a ha (fun τ => sat M U τ a) (fun r s => ia r s ha)
  | bd i j a ia =>
    have he := (w.iff_iff _ _).mp (w.ax (.bd i j a ha.1))
    rw [he, sat]
    have ht := m.quantifier h i (imp (.atom (.le i j)) a)
      ⟨True.intro,ha.2⟩ (fun τ => M.le (τ i) (τ j) → sat M U τ a) (by
        intro τ v r s
        rw [v.imp, r.atom, ia r s ha.2]
        rfl)
    simpa only [set_self] using ht


end Frame

theorem complete_aux [Index P] {a : Form P} (hb : ∀ z ∈ b, z.WF) (hw : a.WF)
    (sem : ∀ {D : Type} [Nonempty D] (M : Str D), M.Models b →
      Induction ι M → ∀ (U : P → D → Prop) (σ : Val D), sat M U σ a) :
    Provable ι b a := by
  apply Classical.byContradiction
  intro h
  obtain ⟨v,hv,hno⟩ := Frame.rich_counter hw h
  have truth : ∀ c : Fm, c.WF → Provable ι b c → v.model.sat v.name c := by
    intro c hc ht
    exact (sat_embed v.model v.interp v.name c).mp
      ((v.matches_model.truth hv c.embed ((wf_embed c).mpr hc)).mp (v.thm (embed_proof ht)))
  have hm := base_of_world hb truth
  have hind := induction_of_world truth
  exact hno ((v.matches_model.truth hv a hw).mpr (sem v.model hm hind v.interp v.name))

theorem complete {a : Fm} (hb : ∀ z ∈ b, z.WF) (hw : a.WF)
    (sem : ∀ {D : Type} [Nonempty D] (M : Str D), M.Models b →
      Induction ι M → M.Valid a) : Provable ι b a := by
  letI : Index Empty := ⟨(fun i => nomatch i), by intro i; cases i⟩
  apply complete_aux hb hw
  intro D _ M hm hi U σ
  simpa only [embed_empty] using (sat_embed M U σ a).mpr (sem M hm hi σ)

theorem provable_iff {a : Fm} (hb : ∀ z ∈ b, z.WF) (hw : a.WF) :
    Provable ι b a ↔ ∀ {D : Type} [Nonempty D] (M : Str D), M.Models b →
      Induction ι M → M.Valid a :=
  ⟨fun h _ _ _ hm hi => sound hm hi h, complete hb hw⟩

end SIT.FragCalc
