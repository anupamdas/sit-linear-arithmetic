import SIT.FragCalc
import SIT.AuxCode
import SIT.AuxSemantics

/-!
# Canonical frames for variable induction classes

This is the construction of AuxWorld through AuxHenkin generalised
to the actual derivability relation of the selected fragment.
-/
namespace SIT.FragCalc.Frame
open Aux (Index code code_inj)

section
variable {P : Type} {ι : Fm → Bool}
open Form

structure World (P : Type) (ι : Fm → Bool) (b : List Fm) where
  holds : Form P → Prop
  thm : ∀ {a : Form P}, Provable ι b a → holds a
  imp : ∀ a c : Form P, holds (a.imp c) ↔ (holds a → holds c)
  neg : ∀ a : Form P, holds a.neg ↔ ¬ holds a

variable {b : List Fm} {a c : Form P} {x y : Nat}

def Rel (x : Nat) (w u : World P ι b) : Prop :=
  ∀ a, w.holds (Form.all x a) → u.holds a

def Rich (w : World P ι b) : Prop :=
  ∀ (x : Nat) (a : Form P), a.WF → w.holds (ex x a) → ∀ l : List Nat,
    ∃ y, y ∉ l ∧ w.holds (ex x (conj (Form.eq x y) a))

namespace World
variable (w : World P ι b)

theorem mp (h : w.holds (a.imp c)) (ha : w.holds a) : w.holds c :=
  (w.imp _ _).mp h ha

theorem ax {a : Form P} (ha : Ax ι b P a) : w.holds a := w.thm (.ax ha)

theorem iff_iff (a c : Form P) : w.holds (a.iff c) ↔ (w.holds a ↔ w.holds c) := by
  constructor
  · intro h
    exact ⟨(w.imp _ _).mp (w.mp (w.ax (.iL _ _)) h),
      (w.imp _ _).mp (w.mp (w.ax (.iR _ _)) h)⟩
  · intro h
    exact w.mp (w.mp (w.ax (.iI _ _)) ((w.imp _ _).mpr h.mp)) ((w.imp _ _).mpr h.mpr)

theorem conj_iff (a c : Form P) : w.holds (conj a c) ↔ (w.holds a ∧ w.holds c) := by
  classical
  simp [conj, w.neg, w.imp]

end World
end

/-!
# Propositional extension of a set of assumptions

The assumptions can be used only by modus ponens. Generalization is
already available inside a closed theorem. Each stage considers the
formula with a particular numerical code, and the union is closed
deductively only after the construction.
-/

section
variable {P : Type} {ι : Fm → Bool}

open Form

inductive Ded (ι : Fm → Bool) (b : List Fm) (Γ : Form P → Prop) : Form P → Prop where
  | thm {a} (h : Provable ι b a) : Ded ι b Γ a
  | hyp {a} (h : Γ a) : Ded ι b Γ a
  | mp {a c} (h : Ded ι b Γ (imp a c)) (ha : Ded ι b Γ a) : Ded ι b Γ c

variable {b : List Fm} {Γ Δ : Form P → Prop} {a c : Form P}

namespace Ded

theorem core (ι : Fm → Bool) (b : List Fm) (Γ : Form P → Prop) : HProp.Core (Ded ι b Γ) where
  k A B := .thm (.ax (.k A B))
  s A B C := .thm (.ax (.s A B C))
  mp := Ded.mp
  cl A B := .thm (.ax (.cl A B))

theorem weaken (h : Ded ι b Γ a) (hsub : ∀ z, Γ z → Δ z) : Ded ι b Δ a := by
  induction h with
  | thm hp => exact .thm hp
  | hyp hz => exact .hyp (hsub _ hz)
  | mp _ _ ih ia => exact .mp ih ia

theorem deduct (h : Ded ι b (fun z => Γ z ∨ z = a) c) : Ded ι b Γ (imp a c) := by
  let d := core ι b Γ
  induction h with
  | thm hp => exact d.weaken (.thm hp) a
  | hyp hz =>
    rcases hz with hz | rfl
    · exact d.weaken (.hyp hz) a
    · exact d.identity _
  | mp _ _ ih ia => exact d.under ih ia

end Ded

variable [Index P]

namespace Linden

/-- Consider at most one new formula at a time. Codes with no formula
    simply leave the current set unchanged. -/
def stage (ι : Fm → Bool) (b : List Fm) (Γ : Form P → Prop) (a : Form P) : Nat → Form P → Prop
  | 0 => Γ
  | n + 1 =>
    let S := stage ι b Γ a n
    fun z => S z ∨ (code z = n ∧ ¬ Ded ι b (fun y => S y ∨ y = z) a)

def limit (ι : Fm → Bool) (b : List Fm) (Γ : Form P → Prop) (a : Form P) (z : Form P) : Prop :=
  ∃ n, stage ι b Γ a n z

theorem mono {m n : Nat} (h : m ≤ n) (z : Form P) :
    stage ι b Γ a m z → stage ι b Γ a n z := by
  induction h with
  | refl => exact fun h => h
  | step _ ih => exact fun h => Or.inl (ih h)

theorem avoids (h : ¬ Ded ι b Γ a) (n : Nat) : ¬ Ded ι b (stage ι b Γ a n) a := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro hd
    let S := stage ι b Γ a n
    let add := fun z => code z = n ∧ ¬ Ded ι b (fun y => S y ∨ y = z) a
    by_cases he : ∃ z, add z
    · obtain ⟨z, hz, hn⟩ := he
      apply hn
      apply hd.weaken
      intro y hy
      rcases hy with hy | ⟨hcode, _⟩
      · exact Or.inl hy
      · exact Or.inr (code_inj (hcode.trans hz.symm))
    · apply ih
      exact hd.weaken (fun z hz => hz.resolve_right (fun h => he ⟨z, h⟩))

/-- A finite proof uses hypotheses from a single stage. -/
theorem finite (h : Ded ι b (limit ι b Γ a) c) : ∃ n, Ded ι b (stage ι b Γ a n) c := by
  induction h with
  | thm hp => exact ⟨0, .thm hp⟩
  | hyp hz =>
    obtain ⟨n, hn⟩ := hz
    exact ⟨n, .hyp hn⟩
  | mp _ _ ih ia =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := ia
    exact ⟨max n m, .mp (hn.weaken (mono (Nat.le_max_left n m)))
      (hm.weaken (mono (Nat.le_max_right n m)))⟩

/-- If a formula was omitted, the stage at its code supplies a
    deduction of the forbidden conclusion from that formula. -/
theorem maximal (h : ¬ Ded ι b (limit ι b Γ a) c) : Ded ι b (limit ι b Γ a) (imp c a) := by
  apply Ded.deduct
  apply Classical.byContradiction
  intro hnot
  apply h
  apply Ded.hyp
  refine ⟨code c + 1, Or.inr ⟨rfl, ?_⟩⟩
  intro hd
  apply hnot
  apply hd.weaken
  intro z hz
  exact Or.imp_left (fun hh => ⟨code c, hh⟩) hz

end Linden

theorem extend (h : ¬ Ded ι b Γ a) :
    ∃ w : World P ι b, (∀ z, Γ z → w.holds z) ∧ ¬ w.holds a := by
  let S := Linden.limit ι b Γ a
  let d := Ded.core ι b S
  have hmiss : ¬ Ded ι b S a := by
    intro hp
    obtain ⟨n, hn⟩ := Linden.finite hp
    exact Linden.avoids h n hn
  have na : Ded ι b S a.neg := by
    apply Classical.byContradiction
    intro hn
    exact hmiss (.mp (d.clavius a) (Linden.maximal hn))
  have opposite : ∀ z, ¬ Ded ι b S z → Ded ι b S z.neg := by
    intro z hz
    exact .mp (.mp (d.cp z a) (Linden.maximal hz)) na
  have himp : ∀ x y, Ded ι b S (imp x y) ↔ (Ded ι b S x → Ded ι b S y) := by
    intro x y
    constructor
    · exact fun p q => .mp p q
    · intro f
      by_cases hx : Ded ι b S x
      · exact d.weaken (f hx) x
      · exact .mp (d.absurd x y) (opposite x hx)
  have hneg : ∀ z, Ded ι b S (neg z) ↔ ¬ Ded ι b S z := by
    intro z
    exact ⟨fun hn hz => hmiss (.mp (.mp (d.absurd z a) hn) hz), opposite z⟩
  let w : World P ι b := ⟨Ded ι b S, fun hp => .thm hp, himp, hneg⟩
  exact ⟨w, fun z hz => Ded.hyp ⟨0, hz⟩, hmiss⟩

end

/-!
# Quantifiers in canonical worlds

The relation for a single variable is an equivalence relation. It preserves
well-formed formulas without a free occurrence of that variable. Both
facts follow directly from object-theory derivations.
-/

section
variable {P : Type} {ι : Fm → Bool}
open Form

variable {b : List Fm} {w u t : World P ι b} {x : Nat} {a : Form P}

theorem Rel.refl (w : World P ι b) (x : Nat) : Rel x w w := by
  intro A h
  exact w.mp (w.ax (.t x A)) h

theorem Rel.trans (r : Rel x w u) (s : Rel x u t) : Rel x w t := by
  intro A h
  have h₄ : w.holds (all x (all x A)) := w.mp (w.ax (.four x A)) h
  exact s A (r _ h₄)

theorem Rel.symm (r : Rel x w u) : Rel x u w := by
  intro A h
  apply Classical.byContradiction
  intro ha
  have h₁ : ¬ w.holds (all x A) := fun h' => ha (Rel.refl w x A h')
  have h₂ : w.holds (all x (neg (all x A))) :=
    w.mp (w.ax (.five x A)) ((w.neg _).mpr h₁)
  exact (u.neg _).mp (r _ h₂) h

theorem Rel.preserve (r : Rel x w u) (wf : a.WF) (hf : a.Fresh x) :
    w.holds a ↔ u.holds a := by
  have vac := Provable.vac_of_fresh (ι := ι) (b := b) wf hf
  exact ⟨fun h => r a (w.mp (w.thm vac) h),
    fun h => r.symm a (u.mp (u.thm vac) h)⟩

/-- Commutation of existentials follows from commutation of the universals
    applied to the negated matrix. It needs no witness construction. -/
theorem World.ex_comm (w : World P ι b) (x y : Nat) (a : Form P) :
    w.holds (ex x (ex y a)) → w.holds (ex y (ex x a)) := by
  let k := hilbertModal ι b P
  have h₁ : Provable ι b ((all y (Form.neg (ex x a))).imp (all y (all x (Form.neg a)))) :=
    k.allMono (k.doubleNegElim _) y
  have h₂ := k.chain h₁ (k.comm y x (Form.neg a))
  have h₃ : Provable ι b ((all y (Form.neg (ex x a))).imp (all x (Form.neg (ex y a)))) :=
    k.chain h₂ (k.allMono (k.doubleNegIntro _) x)
  exact (w.imp _ _).mp (w.thm (k.mp (k.cp _ _) h₃))

/-- Propositional derivations from the universal consequences at w lift
    back under the same variable by distribution. Only outright theorems
    are generalized. -/
theorem World.all_of_ded (w : World P ι b) (x : Nat) {a : Form P}
    (h : Ded ι b (fun z => w.holds (all x z)) a) : w.holds (all x a) := by
  induction h with
  | thm ht => exact w.thm (Provable.gen x ht)
  | hyp hh => exact hh
  | mp _ _ ih ia => exact w.mp (w.mp (w.ax (.dist x _ _)) ih) ia

/-- Truth of a universal quantification in the canonical frame. -/
theorem World.all_iff [Index P] (w : World P ι b) (x : Nat) (a : Form P) :
    w.holds (all x a) ↔ ∀ u, Rel x w u → u.holds a := by
  constructor
  · exact fun h _ r => r a h
  · intro h
    apply Classical.byContradiction
    intro hnot
    have nd : ¬ Ded ι b (fun z => w.holds (all x z)) a :=
      fun hd => hnot (w.all_of_ded x hd)
    obtain ⟨u, r, na⟩ := extend nd
    exact na (h u r)

/-- The existential dual gives a possibly different canonical world. -/
theorem World.ex_iff [Index P] (w : World P ι b) (x : Nat) (a : Form P) :
    w.holds (ex x a) ↔ ∃ u, Rel x w u ∧ u.holds a := by
  rw [Form.ex, w.neg, w.all_iff]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hno
    exact h (fun u r => (u.neg _).mpr (fun ha => hno ⟨u, r, ha⟩))
  · rintro ⟨u,r,hu⟩ h
    exact (u.neg _).mp (h u r) hu

end

/-!
# Atomic congruence in canonical worlds

A simultaneous change of representatives is decomposed into the actual
one-coordinate axioms of the Hilbert calculus. Equality itself uses the
symmetry and transitivity axioms. The renaming need not be injective.
-/

section
variable {P : Type} {ι : Fm → Bool}

def rename (f : Nat → Nat) : Atom → Atom
  | .eq x y => .eq (f x) (f y)
  | .zero x => .zero (f x)
  | .succ x y => .succ (f x) (f y)
  | .add x y z => .add (f x) (f y) (f z)
  | .mul x y z => .mul (f x) (f y) (f z)
  | .le x y => .le (f x) (f y)

theorem vars_rename (a : Atom) (f : Nat → Nat) :
    (rename f a).vars = a.vars.map f := by
  cases a <;> rfl

theorem atomic_rename {D : Type} (M : Semantics.Str D) (σ : Semantics.Val D)
    (a : Atom) (f : Nat → Nat) :
    M.atomic σ (rename f a) ↔ M.atomic (fun i => σ (f i)) a := by
  cases a <;> rfl

variable {b : List Fm}

private theorem coord_iff (w : World P ι b) (c : Coord) {x y : Nat}
    (h : w.holds (Form.eq x y)) :
    w.holds (Form.atom (c.fill y)) ↔ w.holds (Form.atom (c.fill x)) := by
  have h' := w.mp (w.ax (.eqSymm x y)) h
  exact ⟨(w.imp _ _).mp (w.mp (w.ax (.congr c y x)) h'),
    (w.imp _ _).mp (w.mp (w.ax (.congr c x y)) h)⟩

private theorem eq_chain (w : World P ι b) {x y z : Nat}
    (h : w.holds (Form.eq x y)) (k : w.holds (Form.eq y z)) :
    w.holds (Form.eq x z) :=
  w.mp (w.mp (w.ax (.eqTrans x y z)) h) k

theorem World.rename_iff (w : World P ι b) (a : Atom) (f : Nat → Nat)
    (hf : ∀ i, w.holds (Form.eq i (f i))) :
    w.holds (Form.atom (rename f a)) ↔ w.holds (Form.atom a) := by
  cases a with
  | eq x y =>
    have hx := w.mp (w.ax (.eqSymm x (f x))) (hf x)
    have hy := w.mp (w.ax (.eqSymm y (f y))) (hf y)
    exact ⟨fun h => eq_chain w (eq_chain w (hf x) h) hy,
      fun h => eq_chain w (eq_chain w hx h) (hf y)⟩
  | zero x => exact coord_iff w .zero (hf x)
  | succ x y =>
    exact (coord_iff w (.succL (f y)) (hf x)).trans (coord_iff w (.succR x) (hf y))
  | le x y =>
    exact (coord_iff w (.leL (f y)) (hf x)).trans (coord_iff w (.leR x) (hf y))
  | add x y z =>
    exact (coord_iff w (.addL (f y) (f z)) (hf x)).trans
      ((coord_iff w (.addM x (f z)) (hf y)).trans (coord_iff w (.addR x y) (hf z)))
  | mul x y z =>
    exact (coord_iff w (.mulL (f y) (f z)) (hf x)).trans
      ((coord_iff w (.mulM x (f z)) (hf y)).trans (coord_iff w (.mulR x y) (hf z)))

end

/-!
# Fresh names in canonical worlds

An existential in a rich world has a witness equal to a variable outside
any prescribed finite list. Copying the value of another variable keeps
this property. We first give the copied value a fresh name so that the
equality axiom applies after commuting the quantifiers.
-/

section
variable {P : Type} {ι : Fm → Bool}
open Form

variable {b : List Fm} {w u : World P ι b} {x y z : Nat}

private theorem keep_eq (r : Rel x w u) (hy : x ≠ y) (hz : x ≠ z) :
    w.holds (Form.eq y z) ↔ u.holds (Form.eq y z) :=
  r.preserve (a := Form.eq y z) True.intro (by simp [Form.eq, Fresh, Atom.vars, hy, hz])

/-- Two x-alternatives assigning x the value of y agree on formulas
where y has no free occurrence. -/
theorem Rel.copy_preserve (r : Rel x w u)
    (hw : w.holds (Form.eq x y)) (hu : u.holds (Form.eq x y))
    {a : Form P} (ha : a.WF) (hf : a.Fresh y) (h : w.holds a) : u.holds a := by
  have hv := w.mp (w.thm (Provable.vac_of_fresh ha hf)) h
  have hstep := w.mp (w.mp (w.ax (.ax12 x y a)) hw) hv
  exact u.mp (r _ hstep) hu

theorem Rich.aliases [Index P] (h : Rich w) (x : Nat) (l : List Nat) :
    ∃ y, y ∉ l ∧ w.holds (Form.eq x y) := by
  have he := w.ax (.den (x + 1) x (by omega))
  obtain ⟨y, hy, hex⟩ := h (x + 1) (Form.eq (x + 1) x) True.intro he ((x + 1) :: l)
  simp only [List.mem_cons, not_or] at hy
  obtain ⟨v, r, hv⟩ := (w.ex_iff _ _).mp hex
  obtain ⟨hzy, hzx⟩ := (v.conj_iff _ _).mp hv
  have hxz := v.mp (v.ax (.eqSymm _ _)) hzx
  have hxy := v.mp (v.mp (v.ax (.eqTrans _ _ _)) hxz) hzy
  exact ⟨y, hy.2, (keep_eq r (by omega : x + 1 ≠ x) (Ne.symm hy.1)).mpr hxy⟩

private theorem move_in [Index P] (r : Rel x w u) (hzx : z ≠ x) (hzy : z ≠ y)
    (hxy : u.holds (Form.eq x y)) {a : Form P} (he : u.holds (ex z a)) :
    w.holds (ex z (ex x (conj (Form.eq x y) a))) := by
  obtain ⟨v, s, hv⟩ := (u.ex_iff _ _).mp he
  have hvxy := (keep_eq s hzx hzy).mp hxy
  apply w.ex_comm x z
  exact (w.ex_iff _ _).mpr ⟨u, r, (u.ex_iff _ _).mpr
    ⟨v, s, (v.conj_iff _ _).mpr ⟨hvxy, hv⟩⟩⟩

private theorem move_out [Index P] {k : Nat} (hzx : z ≠ x) (hzy : z ≠ y) (hkx : k ≠ x)
    {a : Form P} (he : w.holds (ex z (conj (Form.eq z k) (ex x (conj (Form.eq x y) a))))) :
    ∃ v, Rel x w v ∧ v.holds (Form.eq x y) ∧ v.holds (ex z (conj (Form.eq z k) a)) := by
  obtain ⟨s, rs, hs⟩ := (w.ex_iff _ _).mp he
  obtain ⟨hszk, hse⟩ := (s.conj_iff _ _).mp hs
  obtain ⟨t, rt, ht⟩ := (s.ex_iff _ _).mp hse
  obtain ⟨htxy, hta⟩ := (t.conj_iff _ _).mp ht
  have htzk := (keep_eq rt hzx.symm hkx.symm).mp hszk
  let matrix : Form P := conj (Form.eq x y) (conj (Form.eq z k) a)
  have hmat : t.holds matrix := (t.conj_iff _ _).mpr
    ⟨htxy, (t.conj_iff _ _).mpr ⟨htzk, hta⟩⟩
  have swapped := w.ex_comm z x matrix ((w.ex_iff _ _).mpr
    ⟨s, rs, (s.ex_iff _ _).mpr ⟨t, rt, hmat⟩⟩)
  obtain ⟨v, rv, hv⟩ := (w.ex_iff _ _).mp swapped
  obtain ⟨d, rd, hd⟩ := (v.ex_iff _ _).mp hv
  obtain ⟨hdxy, hda⟩ := (d.conj_iff _ _).mp hd
  exact ⟨v, rv, (keep_eq rd hzx hzy).mpr hdxy, (v.ex_iff _ _).mpr ⟨d, rd, hda⟩⟩

theorem Rich.update [Index P] (h : Rich w) (r : Rel x w u) (hne : x ≠ y)
    (hu : u.holds (Form.eq x y)) : Rich u := by
  intro z a ha he l
  by_cases hzx : z = x
  · subst z
    have hwe := (r.preserve (a := ex x a) ha (Or.inl rfl)).mpr he
    obtain ⟨k, hk, hwk⟩ := h x a ha hwe l
    exact ⟨k, hk, (r.preserve (a := ex x (conj (Form.eq x k) a))
      ⟨True.intro, ha⟩ (Or.inl rfl)).mp hwk⟩
  obtain ⟨d, hd, hyd⟩ := h.aliases y (x :: z :: a.vars)
  simp only [List.mem_cons, not_or] at hd
  have hud := (keep_eq r hne (Ne.symm hd.1)).mp hyd
  have hxd := u.mp (u.mp (u.ax (.eqTrans _ _ _)) hu) hud
  have hin := move_in r hzx (Ne.symm hd.2.1) hxd he
  obtain ⟨k, hk, hwk⟩ := h z (ex x (conj (Form.eq x d) a))
    ⟨True.intro, ha⟩ hin (x :: d :: l)
  simp only [List.mem_cons, not_or] at hk
  obtain ⟨v, rv, hvd, hve⟩ := move_out hzx (Ne.symm hd.2.1) hk.1 hwk
  have hf : (ex z (conj (Form.eq z k) a)).Fresh d :=
    Or.inr ⟨by simp [Form.eq, Fresh, Atom.vars, hd.2.1, Ne.symm hk.2.1],
      fresh_of_not_mem_vars hd.2.2⟩
  exact ⟨k, hk.2.2, (rv.symm.trans r).copy_preserve hvd hxd
    ⟨True.intro, ha⟩ hf hve⟩

end

/-!
# Witness requirements in the canonical frame

Each step adds one implication to the list of requirements. This
preserves satisfiability, possibly at a different world. A finite
propositional deduction from the union would already hold in every
world satisfying one finite stage.
-/

section
variable {P : Type} {ι : Fm → Bool}
open Form

namespace Henkin

variable {b : List Fm} {a : Form P} {Γ : List (Form P)}

/-- The extra number requests a witness index above a given bound. -/
structure Request (P : Type) where
  x : Nat
  k : Nat
  body : Form P
  wf : body.WF

/-- Here the constructor is only an injective encoding of a triple. -/
def Request.index [Index P] (r : Request P) := code (.bd r.x r.k r.body)

theorem Request.index_inj [Index P] {r s : Request P} (h : r.index = s.index) : r = s := by
  obtain ⟨x, k, body, hw⟩ := r
  obtain ⟨y, l, other, ho⟩ := s
  obtain ⟨rfl, rfl, rfl⟩ := Form.bd.inj (code_inj h)
  rfl

theorem le_sum {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    rw [List.sum_cons]
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

def Request.names (r : Request P) (Γ : List (Form P)) :=
  r.x :: r.k :: (r.body.vars ++ Γ.flatMap Form.vars)

def Request.fresh (r : Request P) (Γ : List (Form P)) := (r.names Γ).sum + 1

theorem Request.outside (r : Request P) (Γ : List (Form P)) :
    r.fresh Γ ∉ r.names Γ :=
  fun h => Nat.not_succ_le_self _ (le_sum h)

theorem Request.above (r : Request P) (Γ : List (Form P)) : r.k < r.fresh Γ :=
  Nat.lt_succ_of_le (le_sum (l := r.names Γ) (by simp [names]))

def Request.requirement (r : Request P) (y : Nat) : Form P :=
  imp (ex r.x r.body) (ex r.x (conj (Form.eq r.x y) r.body))

theorem Request.requirement_wf (r : Request P) (y : Nat) : (r.requirement y).WF :=
  ⟨r.wf, True.intro, r.wf⟩

def Models (w : World P ι b) (Γ : List (Form P)) := ∀ z ∈ Γ, w.holds z

def Good (ι : Fm → Bool) (b : List Fm) (Γ : List (Form P)) :=
  (∀ z ∈ Γ, z.WF) ∧ ∃ w : World P ι b, Models w Γ

/-- If the existential holds, choose a world witnessing it. Reassign y
    there to match x and commute the two existential quantifiers. -/
theorem Request.realize [Index P] (r : Request P) (w : World P ι b) (y : Nat)
    (hy : y ≠ r.x) (ha : y ∉ r.body.vars) :
    ∃ u : World P ι b, Rel y w u ∧ u.holds (r.requirement y) := by
  by_cases he : w.holds (ex r.x r.body)
  · obtain ⟨s, rs, hs⟩ := (w.ex_iff _ _).mp he
    obtain ⟨t, rt, ht⟩ := (s.ex_iff y (Form.eq y r.x)).mp (s.ax (.den y r.x hy))
    have hm := t.mp (t.ax (.eqSymm y r.x)) ht
    have hbody := (rt.preserve r.wf (fresh_of_not_mem_vars ha)).mp hs
    have hc := (t.conj_iff _ _).mpr ⟨hm, hbody⟩
    have hex := (w.ex_iff r.x _).mpr ⟨s, rs, (s.ex_iff y _).mpr ⟨t, rt, hc⟩⟩
    obtain ⟨u, ru, hu⟩ := (w.ex_iff y _).mp (w.ex_comm r.x y _ hex)
    exact ⟨u, ru, (u.imp _ _).mpr (fun _ => hu)⟩
  · exact ⟨w, Rel.refl w y, (w.imp _ _).mpr (fun h => False.elim (he h))⟩

def Request.add (r : Request P) (Γ : List (Form P)) :=
  r.requirement (r.fresh Γ) :: Γ

theorem Request.good_add [Index P] (r : Request P) (h : Good ι b Γ) : Good ι b (r.add Γ) := by
  obtain ⟨hw, w, hm⟩ := h
  let y := r.fresh Γ
  have hf : y ∉ r.names Γ := r.outside Γ
  simp only [names, List.mem_cons, List.mem_append, not_or] at hf
  obtain ⟨u, hu, hs⟩ := r.realize w y hf.1 hf.2.2.1
  constructor
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact r.requirement_wf _
    · exact hw z hz
  · refine ⟨u, ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hs
    · have hy : y ∉ z.vars :=
        fun hy => hf.2.2.2 (List.mem_flatMap.mpr ⟨z, hz, hy⟩)
      exact (hu.preserve (hw z hz) (fresh_of_not_mem_vars hy)).mp (hm z hz)

noncomputable def nextList [Index P] (n : Nat) (Γ : List (Form P)) : List (Form P) := by
  classical
  exact if h : ∃ r : Request P, r.index = n then (Classical.choose h).add Γ else Γ

theorem at_index [Index P] (r : Request P) : nextList r.index Γ = r.add Γ := by
  have h : ∃ s : Request P, s.index = r.index := ⟨r, rfl⟩
  unfold nextList
  rw [dif_pos h, Request.index_inj (Classical.choose_spec h)]

theorem next_good [Index P] (n : Nat) (h : Good ι b Γ) : Good ι b (nextList n Γ) := by
  unfold nextList
  split
  · exact Request.good_add _ h
  · exact h

noncomputable def stage [Index P] (a : Form P) : Nat → List (Form P)
  | 0 => [neg a]
  | n+1 => nextList n (stage a n)

/-- Every requirement remains in all later lists. -/
theorem mono [Index P] {m n : Nat} (h : m ≤ n) : ∀ z ∈ stage a m, z ∈ stage a n := by
  intro z hz
  induction h with
  | refl => exact hz
  | step _ ih =>
    rw [stage]
    unfold nextList
    split
    · exact List.mem_cons_of_mem _ ih
    · exact ih

theorem no_hyp (h : Ded ι b (fun _ => False) a) : Provable ι b a := by
  induction h with
  | thm p => exact p
  | hyp p => exact False.elim p
  | mp _ _ ih ia => exact ih.mp ia

theorem good_stage [Index P] (hw : a.WF) (hn : ¬ Provable ι b a) (n : Nat) : Good ι b (stage a n) := by
  induction n with
  | zero =>
    obtain ⟨w, _, hw'⟩ := extend (ι := ι) (b := b) (Γ := fun _ => False) (a := a)
      (fun hd => hn (no_hyp hd))
    constructor
    · intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact hw
    · refine ⟨w, ?_⟩
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact (w.neg a).mpr hw'
  | succ n ih => exact next_good n ih

def union [Index P] (a z : Form P) := ∃ n, z ∈ stage a n

theorem finite [Index P] {z : Form P} (h : Ded ι b (union a) z) :
    ∃ n, ∀ w : World P ι b, Models w (stage a n) → w.holds z := by
  induction h with
  | thm hp => exact ⟨0, fun w _ => w.thm hp⟩
  | hyp hz =>
    obtain ⟨n, hn⟩ := hz
    exact ⟨n, fun _ h => h _ hn⟩
  | mp _ _ ih ia =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := ia
    refine ⟨max n m, fun w h => ?_⟩
    exact w.mp (hn w (fun u hu => h u (mono (Nat.le_max_left n m) u hu)))
      (hm w (fun u hu => h u (mono (Nat.le_max_right n m) u hu)))

theorem avoids [Index P] (hw : a.WF) (hn : ¬ Provable ι b a) : ¬ Ded ι b (union a) a := by
  intro hd
  obtain ⟨n, hf⟩ := finite hd
  obtain ⟨w, hm⟩ := (good_stage hw hn n).2
  exact (w.neg a).mp (hm _ (mono (Nat.zero_le n) _ (List.mem_singleton_self _))) (hf w hm)

theorem rich [Index P] {w : World P ι b} (h : ∀ z, union a z → w.holds z) : Rich w := by
  intro x A hA he l
  let r : Request P := ⟨x, l.sum, A, hA⟩
  let Γ := stage a r.index
  let y := r.fresh Γ
  have hy : y ∉ l := fun hl => Nat.not_le_of_gt (r.above Γ) (le_sum hl)
  have hr : union a (r.requirement y) := by
    refine ⟨r.index + 1, ?_⟩
    rw [stage, at_index]
    exact List.mem_cons_self ..
  exact ⟨y, hy, w.mp (h _ hr) he⟩

end Henkin

/-- A failure of provability has a counterworld with witnesses outside
    any prescribed finite list of variables. -/
theorem rich_counter [Index P] {b : List Fm} {a : Form P} (hw : a.WF) (hn : ¬ Provable ι b a) :
    ∃ w : World P ι b, Rich w ∧ ¬ w.holds a := by
  obtain ⟨w, h, ha⟩ := extend (Henkin.avoids hw hn)
  exact ⟨w, Henkin.rich h, ha⟩

end

end SIT.FragCalc.Frame
