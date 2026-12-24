import Bound.Scale

/-! # A semantic Parikh theorem over classes of functional structures

Two input and two output slots. Upward preservation for the generated
initial segment and downward transfer from a countable ultraproduct
are stated separately. No effective uniformity in the matrix is claimed.
-/

namespace SIT.Parikh
open Semantics FragBuss Rank.Ultra
noncomputable section

abbrev Theory := ∀ {D : Type}, Ops D → Prop
abbrev Relation := ∀ {D : Type}, Ops D → D → D → D → D → Prop

structure Stable (C : Theory) : Prop where
  small : ∀ {D : Type} {R : Ops D}, C R → SmallOps R
  product : ∀ F : Family, (∀ i, C (F.ops i)) → C F.prod
  initial : ∀ {D : Type} {R : Ops D}, C R → ∀ U : Blocks.Domain R, U.Initial → C U.ops

structure Transfers (P : Relation) : Prop where
  up : ∀ {D : Type} {R : Ops D} (U : Blocks.Domain R), U.Initial →
    ∀ x y v w : U.El, P U.ops x y v w → P R x.val y.val v.val w.val
  down : ∀ (F : Family) (x y v w : F.Input),
    P F.prod (el x) (el y) (el v) (el w) →
    Often (fun i => P (F.ops i) (x i) (y i) (v i) (w i))

def Total (C : Theory) (P : Relation) :=
  ∀ {D : Type} (R : Ops D), C R → ∀ x y, ∃ v w, P R x y v w

def Bounded (C : Theory) (P : Relation) (d : ℕ) :=
  ∀ {D : Type} (R : Ops D), C R → ∀ x y, ∃ v w,
    R.le v (quota R.toOps (R.add x y) d) ∧ R.le w (quota R.toOps (R.add x y) d) ∧ P R x y v w

variable {C : Theory} {P : Relation}

theorem parikh (c : Stable C) (h : Transfers P) (t : Total C P) :
    ∃ d, Bounded C P d := by
  by_contra fail
  have bad (d : ℕ) : ∃ (D : Type) (R : Ops D), C R ∧
      ∃ x y, ∀ v w, R.le v (quota R.toOps (R.add x y) d) →
         R.le w (quota R.toOps (R.add x y) d) → ¬P R x y v w := by
    by_contra b
    apply fail
    refine ⟨d,fun {D} R r x y => ?_⟩
    by_contra n
    exact b ⟨D,R,r,x,y,fun v w l m p => n ⟨v,w,l,m,p⟩⟩
  let F : Family := ⟨fun i => (bad i).choose,fun i => (bad i).choose_spec.choose⟩
  have e (i : ℕ) : C (F.ops i) := (bad i).choose_spec.choose_spec.1
  let x : F.Input := fun i => (bad i).choose_spec.choose_spec.2.choose
  let y : F.Input := fun i => (bad i).choose_spec.choose_spec.2.choose_spec.choose
  have refuse (i : ℕ) : ∀ v w, (F.ops i).le v
      (quota (F.ops i).toOps ((F.ops i).add (x i) (y i)) i) →
      (F.ops i).le w (quota (F.ops i).toOps ((F.ops i).add (x i) (y i)) i) →
      ¬P (F.ops i) (x i) (y i) v w := (bad i).choose_spec.choose_spec.2.choose_spec.choose_spec
  have m := c.product F e
  have s := c.small m
  let z := F.prod.add (el x) (el y)
  let U := segment s z
  have init : U.Initial := initial s z
  have g : fits F.prod z z := ⟨1,quota_input s.disc z⟩
  let a : U.El := ⟨el x,fits_initial s g ((s.disc.le_iff ..).mpr ⟨el y,rfl⟩)⟩
  let b : U.El := ⟨el y,fits_initial s g ((s.disc.le_iff ..).mpr ⟨el x,s.disc.add_comm ..⟩)⟩
  obtain ⟨v,w,r⟩ := t U.ops (c.initial m U init) a b
  have sat : P F.prod (el x) (el y) v.val w.val := h.up U init _ _ _ _ r
  have bound (q : U.El) : Often (fun i => (F.ops i).le (rep q.val i)
      (quota (F.ops i).toOps ((F.ops i).add (x i) (y i)) i)) := by
    obtain ⟨k,l⟩ := q.2
    change F.prod.le q.val (quota F.prod.toOps (F.prod.add (el x) (el y)) k) at l
    rw [← el_rep q.val,F.add,F.quota_el,F.order] at l
    exact (l.inter (Often.tail (p := fun i => k ≤ i) k (fun _ n => n))).mono
      fun i u => (c.small (e i)).disc.trans u.1 (quota_mono (c.small (e i)).disc u.2 _)
  have both := (bound v).inter (bound w)
  rw [← el_rep v.val,← el_rep w.val] at sat
  obtain ⟨i,⟨l,m⟩,p⟩ := (both.inter (h.down F _ _ _ _ sat)).witness
  exact refuse i _ _ l m p

/-- All the specified successor fragments. -/
def successor (i : ℕ) : Theory := fun R => R.Models i
/-- The functional sharp PIND theory. -/
def polynomial : Theory := fun R => R.Basic ∧ Blocks.PInduction R

theorem successor_stable (i : ℕ) : Stable (successor i) where
  small := fun h => smallOfPind h.toBasic (Blocks.polynomial_of_successor (h.weaken (Nat.zero_le i)))
  product F e := ⟨F.basic (fun j => (e j).toBasic),
    succ_iff.mp (F.scheme (fun j => succ_iff.mpr (e j).ind))⟩
  initial h U e := ⟨U.basic h.toBasic,succ_iff.mp (scheme_domain U e
    (smallOfPind h.toBasic (Blocks.polynomial_of_successor (h.weaken (Nat.zero_le i))))
    (succ_iff.mpr h.ind))⟩

theorem polynomial_stable : Stable polynomial where
  small := fun h => smallOfPind h.1 h.2
  product F e := ⟨F.basic (fun j => (e j).1),pind_iff.mp (F.scheme (fun j => pind_iff.mpr (e j).2))⟩
  initial h U e := ⟨U.basic h.1,pind_iff.mp (scheme_domain U e
    (smallOfPind h.1 h.2) (pind_iff.mpr h.2))⟩

end
end SIT.Parikh
