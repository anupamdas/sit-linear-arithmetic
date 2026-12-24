import Bound.Arithmetic

/-! # The induction hypotheses used for bounding

The case `none` is unrestricted bounded induction and `some i` uses the
actual positive rank test. Both successor and binary-predecessor steps
are supported. The extra parameter cutting off induction is placed
strictly outside the formula's support.
-/
namespace SIT.Parikh
open Semantics FragBuss Rank.Ultra Blocks.Local
noncomputable section

def Allowed (k : Option ℕ) (a : Formula) :=
  a.bounded = true ∧ ∀ i, k = some i → a.rank.pos ≤ i

variable {D : Type} {R : Ops D} {k : Option ℕ} {a : Formula} {u : Bool}

theorem allowed_none : Allowed none a ↔ a.bounded = true := by simp [Allowed]
theorem allowed_some {i : ℕ} : Allowed (some i) a ↔ a.test i = true := by
  simp [Allowed,Formula.test_iff]

def guard (x j : ℕ) (a : Formula) := Formula.imp (.le (.var x) (.var j)) a

theorem Allowed.guard {x j : ℕ} (e : Allowed k a) :
    Allowed k (Parikh.guard x j a) := by
  refine ⟨by simp [Parikh.guard,Formula.bounded,e.1],fun i p => ?_⟩
  simpa [Parikh.guard,Formula.rank,FragRank.Ranks.arrow,FragRank.Ranks.atom,
    FragRank.Ranks.flip,FragRank.Ranks.join] using e.2 i p

theorem eval_congr (R : Ops D) (t : Term) (σ τ : Val D)
    (e : ∀ i, i < slots t → σ i = τ i) : R.eval σ t = R.eval τ t := by
  induction t with
  | var i => exact e i (Nat.lt_succ_self _)
  | zero | one => rfl
  | succ t ih | half t ih | len t ih => rw [Ops.eval,Ops.eval,ih e]
  | add s t h g | mul s t h g | msp s t h g =>
    rw [Ops.eval,Ops.eval,h (fun i l => e i (lt_of_lt_of_le l (le_max_left ..))),
      g (fun i l => e i (lt_of_lt_of_le l (le_max_right ..)))]

theorem sat_congr (R : Ops D) (a : Formula) (σ τ : Val D)
    (e : ∀ i, i < arity a → σ i = τ i) : R.sat σ a ↔ R.sat τ a := by
  have bind {σ τ : Val D} {h : ℕ} (g : ∀ i, i < h → σ i = τ i) (j : ℕ) (x : D) :
      ∀ i, i < h → set σ j x i = set τ j x i := by
    intro i l
    by_cases q : i = j <;> simp [Semantics.set,q,g i l]
  induction a generalizing σ τ with
  | eq s t | le s t =>
    rw [Ops.sat,Ops.sat,eval_congr _ s σ τ (fun i l => e i (lt_of_lt_of_le l (le_max_left ..))),
      eval_congr _ t σ τ (fun i l => e i (lt_of_lt_of_le l (le_max_right ..)))]
  | imp a b h g | iff a b h g =>
    simp only [Ops.sat]
    first | apply imp_congr | apply iff_congr
    · exact h _ _ (fun i l => e i (lt_of_lt_of_le l (le_max_left (arity a) (arity b))))
    · exact g _ _ (fun i l => e i (lt_of_lt_of_le l (le_max_right (arity a) (arity b))))
  | neg a h => exact not_congr (h _ _ e)
  | all j a h => exact forall_congr' (fun x => h _ _ (bind e j x))
  | ex j a h => exact exists_congr (fun x => h _ _ (bind e j x))
  | ball j t a h | bex j t a h =>
    simp only [Ops.sat]
    first | apply forall_congr' | apply exists_congr
    intro x
    have r := bind e j x
    rw [eval_congr _ t _ (set τ j x) (fun i l => r i (lt_of_lt_of_le l (le_max_left (slots t) (arity a))))]
    first | apply imp_congr Iff.rfl | apply and_congr Iff.rfl
    exact h _ _ (fun i l => r i (lt_of_lt_of_le l (le_max_right (slots t) (arity a))))

def src (R : Ops D) (u : Bool) (x : D) := if u then R.half x else x
def dst (R : Ops D) (u : Bool) (x : D) := if u then x else R.succ x

def Scheme (R : Ops D) (k : Option ℕ) (u : Bool) :=
  ∀ a, Allowed k a → ∀ i σ,
  R.sat (set σ i R.zero) a →
  (∀ x, R.sat (set σ i (src R u x)) a → R.sat (set σ i (dst R u x)) a) →
  ∀ x, R.sat (set σ i x) a

theorem succ_iff {i : ℕ} : Scheme R (some i) false ↔ R.Induction i := by
  simp only [Scheme,allowed_some,src,dst,Bool.false_eq_true,if_false,Ops.Induction]
theorem pind_iff : Scheme R (some 0) true ↔ Blocks.PInduction R := by
  simp only [Scheme,allowed_some,src,dst,if_true,Blocks.PInduction]

theorem Scheme.interval (h : Scheme R k u) (b : SmallOps R) (t : Allowed k a)
    {i : ℕ} {σ : Val D} (n : D) (z : R.sat (set σ i R.zero) a)
    (s : ∀ x, R.le x n → R.sat (set σ i (src R u x)) a → R.sat (set σ i (dst R u x)) a) :
    R.sat (set σ i n) a := by
  let j := max i (arity a) + 1
  let τ := set σ j n
  have ij : j ≠ i := by unfold j; omega
  have v (x : D) : R.sat (set τ i x) (guard i j a) ↔
      (R.le x n → R.sat (set σ i x) a) := by
    simp only [guard,Ops.sat,Ops.eval,set_self,set_other ij,τ]
    apply imp_congr Iff.rfl
    apply sat_congr
    intro d hd
    have dj : d ≠ j := by unfold j; omega
    by_cases di : d=i <;> simp [Semantics.set,dj,di]
  have ok : ∀ x, R.sat (set τ i x) (guard i j a) := by
    apply h _ t.guard
    · exact (v _).mpr (fun _ => z)
    intro x e
    apply (v _).mpr
    intro g
    have l : R.le x n := by
      cases u
      · exact b.disc.trans ((b.disc.le_iff ..).mpr ⟨R.one,rfl⟩) g
      · exact g
    have q : R.le (src R u x) n := by
      cases u
      · exact l
      · exact b.disc.trans (b.half _) l
    exact s x l ((v _).mp e q)
  exact (v _).mp (ok n) (b.disc.refl n)

theorem scheme_domain (U : Blocks.Domain R) (e : U.Initial) (b : SmallOps R)
    (h : Scheme R k u) : Scheme U.ops k u := by
  intro a t i σ z s n
  have ab (x : U.El) : U.ops.sat (set σ i x) a ↔ R.sat (set (U.lift σ) i x.val) a := by
    rw [U.bounded e t.1,U.lift_set]
  refine (ab n).mpr (h.interval b t n.val ((ab _).mp z) ?_)
  intro x hx p
  let y : U.El := ⟨x,e n.2 hx⟩
  cases u <;> exact (ab _).mp (s y ((ab _).mpr p))

namespace Family
variable (F : Family)

theorem src_el (f : F.Input) :
    src F.prod u (el f) = el (fun i => src (F.ops i) u (f i)) := by
  cases u
  · rfl
  · exact F.half f

theorem dst_el (f : F.Input) :
    dst F.prod u (el f) = el (fun i => dst (F.ops i) u (f i)) := by
  cases u
  · exact F.succ f
  · rfl

theorem scheme (h : ∀ i, Scheme (F.ops i) k u) : Scheme F.prod k u := by
  intro a t j σ
  have e : F.lift (fun i x => rep (σ x) i) = σ := funext (fun x => el_rep _)
  rw [← e]
  generalize (fun i x => rep (σ x) i) = τ
  intro z s
  rw [F.zero,F.lift_set,F.los] at z
  have step : Often (fun i => ∀ x,
      (F.ops i).sat (set (τ i) j (src (F.ops i) u x)) a →
      (F.ops i).sat (set (τ i) j (dst (F.ops i) u x)) a) := by
    rw [F.often_all]
    intro f
    specialize s (el f)
    rwa [F.src_el,F.dst_el,F.lift_set,F.lift_set,F.los,F.los,← Often.imp_iff] at s
  rw [F.forall_seq]
  intro f
  rw [F.lift_set,F.los]
  exact (z.inter step).mono fun i p => h i a t j (τ i) p.1 p.2 (f i)

end Family
end
end SIT.Parikh
