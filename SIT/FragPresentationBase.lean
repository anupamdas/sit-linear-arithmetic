import SIT.FragMSPGraph
import SIT.FragMonotone

/-!
# A finite relational presentation of the elementary binary laws

The supplied formula L is the graph of binary length at variables 2,3.
No new symbols are introduced. The half graph uses doubling and successor.
All extra laws below are ordinary first-order sentences whenever L has no
other free variables. The forward and reverse model constructions use no
induction. In particular neither construction assumes total exponentiation.
-/
namespace SIT.FragPresentation
open Semantics Form FragBuss

variable {D : Type} {L : Fm}

/-- Use fresh argument slots outside 2,3. -/
def lenAt (L : Fm) (i j : Nat) : Fm :=
  ex 2 (conj (Form.eq 2 i) (ex 3 (conj (Form.eq 3 j) L)))

def halfAt (i j : Nat) : Fm :=
  ex 8 (conj (atom (.add i i 8)) (imp (neg (Form.eq 8 j)) (atom (.succ 8 j))))

def total (P : Nat → Nat → Fm) : Fm := all 4 (ex 5 (P 4 5))

def single (P : Nat → Nat → Fm) : Fm :=
  all 4 (all 5 (all 6 (imp (P 4 5) (imp (P 4 6) (Form.eq 5 6)))))

def lenZero (L : Fm) : Fm :=
  all 4 (imp (atom (.zero 4)) (lenAt L 4 4))

def lenOne (L : Fm) : Fm :=
  all 4 (all 5 (imp (atom (.zero 4)) (imp (atom (.succ 4 5)) (lenAt L 5 5))))

def lenEven (L : Fm) : Fm :=
  all 4 (all 5 (all 6 (all 7
    (imp (neg (atom (.zero 4))) (imp (lenAt L 4 5)
      (imp (atom (.add 4 4 6)) (imp (atom (.succ 5 7)) (lenAt L 6 7))))))))

def lenOdd (L : Fm) : Fm :=
  all 4 (all 5 (all 6 (all 7 (all 8
    (imp (lenAt L 4 5) (imp (atom (.add 4 4 6))
      (imp (atom (.succ 6 7)) (imp (atom (.succ 5 8)) (lenAt L 7 8)))))))))

def lenMono (L : Fm) : Fm :=
  all 4 (all 5 (all 6 (all 7 (imp (atom (.le 4 5))
    (imp (lenAt L 4 6) (imp (lenAt L 5 7) (atom (.le 6 7))))))))

def binary (L : Fm) : Fm :=
  conj (total (fun x y => halfAt y x))
    (conj (single (fun x y => halfAt y x))
      (conj (total (lenAt L)) (conj (single (lenAt L))
      (conj (lenZero L) (conj (lenOne L)
      (conj (lenEven L) (conj (lenOdd L) (lenMono L))))))))

def originalBase (L : Fm) : List Fm := binary L :: Arithmetic.base

def extension (L : Fm) : List Fm := MSP.laws L :: originalBase L

theorem base_mem (L : Fm) : ∀ a ∈ Arithmetic.base, a ∈ extension L :=
  fun _ ha => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)

theorem extension_wf (hw : L.WF) : ∀ a ∈ extension L, a.WF := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | h
  · exact MSP.laws_wf hw
  rcases List.mem_cons.mp h with rfl | h
  · simp [binary,total,single,lenZero,lenOne,lenEven,lenOdd,lenMono,lenAt,halfAt,
      Form.eq,Form.ex,Form.conj,Form.WF,hw]
  · exact FragCalc.base_wf a h

def Half (R : Functional.Ops D) (y x : D) : Prop :=
  R.add x x = y ∨ R.succ (R.add x x) = y

def Laws (R : Functional.Ops D) (P : D → D → Prop) :=
  (∀ y, ∃ x, Half R y x) ∧
  (∀ y x z, Half R y x → Half R y z → x = z) ∧
  (∀ x, ∃ y, P x y) ∧ (∀ x y z, P x y → P x z → y = z) ∧
  P R.zero R.zero ∧ P (R.succ R.zero) (R.succ R.zero) ∧
  (∀ x y, x ≠ R.zero → P x y → P (R.add x x) (R.succ y)) ∧
  (∀ x y, P x y → P (R.succ (R.add x x)) (R.succ y)) ∧
  (∀ x y u v, R.le x y → P x u → P y v → R.le u v)

theorem sat_binary (R : Functional.Ops D) (P : D → D → Prop)
    (h : ∀ σ, R.graphs.sat σ L ↔ P (σ 2) (σ 3)) (σ : Val D) :
    R.graphs.sat σ (binary L) ↔ Laws R P := by
  have len (i j : Nat) (hi : i ≠ 2) (hj : j ≠ 2) (hj₃ : j ≠ 3) (τ : Val D) :
      R.graphs.sat τ (lenAt L i j) ↔ P (τ i) (τ j) := by
    simp [lenAt,Str.sat_ex,Str.sat_conj,Str.sat,Str.atomic,Form.eq,h,hi,hj,hj₃]
  have half (i j : Nat) (hi : i ≠ 8) (hj : j ≠ 8) (τ : Val D) :
      R.graphs.sat τ (halfAt i j) ↔ Half R (τ j) (τ i) := by
    simp [halfAt,Str.sat_ex,Str.sat_conj,Str.sat,Str.atomic,Form.eq,hi,hj,
      Functional.Ops.graphs,Half]
    by_cases e : R.add (τ i) (τ i) = τ j <;> simp [e]
  simp [binary,total,single,lenZero,lenOne,lenEven,lenOdd,lenMono,
    Str.sat_ex,Str.sat_conj,Str.sat,Str.atomic,Form.eq,len,half,Laws,
    Semantics.set]
  simp [Functional.Ops.graphs]
  intro _ _ _ _ _ _
  constructor
  · exact fun ⟨e,o,m⟩ => ⟨fun x y n g => e x y _ _ n g rfl rfl,
      fun x y g => o x y _ _ _ g rfl rfl rfl,m⟩
  · rintro ⟨e,o,m⟩
    refine ⟨?_,?_,m⟩
    · rintro x y _ _ n g rfl rfl
      exact e _ _ n g
    · rintro x y _ _ _ g rfl rfl rfl
      exact o _ _ g

theorem models_extension (R : Ops D) (h : R.Basic)
    (hl : ∀ σ, R.graphs.sat σ L ↔ R.len (σ 2) = σ 3) :
    R.graphs.Models (extension L) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hb
  · intro σ
    apply (MSP.sat_laws R.toOps (fun x y => R.len x = y) hl σ).mpr
    intro x y
    exact ⟨R.msp x y,(h.msp_iff _ _ _).mpr rfl,fun _ => (h.msp_iff _ _ _).mp⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · intro σ
    apply (sat_binary R.toOps (fun x y => R.len x = y) hl σ).mpr
    refine ⟨fun y => ⟨_,(h.half_iff _ y).mp rfl⟩,
      fun y x z hx hz => ((h.half_iff x y).mpr hx).trans ((h.half_iff z y).mpr hz).symm,
      fun _ => ⟨_,rfl⟩,fun _ _ _ a b => a.symm.trans b,h.len_zero,?_,?_,?_,?_⟩
    · rw [h.discrete.succ_zero]
      exact h.len_one
    · rintro x _ n rfl
      exact h.len_even x n
    · rintro x _ rfl
      exact h.len_odd x
    · rintro x y _ _ le rfl rfl
      exact h.len_mono le
  exact h.discrete.models _ hb

private theorem str_ext (M N : Str D)
    (z : ∀ x, M.zero x ↔ N.zero x) (s : ∀ x y, M.succ x y ↔ N.succ x y)
    (a : ∀ x y t, M.add x y t ↔ N.add x y t) (u : ∀ x y t, M.mul x y t ↔ N.mul x y t)
    (l : M.le = N.le) : M = N := by
  have ez : M.zero = N.zero := funext fun x => propext (z x)
  have es : M.succ = N.succ := funext fun x => funext fun y => propext (s x y)
  have ea : M.add = N.add := funext fun x => funext fun y => funext fun t => propext (a x y t)
  have eu : M.mul = N.mul := funext fun x => funext fun y => funext fun t => propext (u x y t)
  cases M
  cases N
  simp_all

theorem functional {M : Str D} (r : RingOps M) :
    ∃ B : Functional.Ops D, M = B.graphs ∧ B.Discrete := by
  let B : Functional.Ops D := ⟨r.emb 0,r.emb 1,r.addFn,r.mulFn,M.le⟩
  refine ⟨B,str_ext _ _ r.zero r.succ_iff r.add_iff r.mul_iff rfl,?_⟩
  exact ⟨r.add_zero,r.mul_zero,r.mul_one,r.add_comm,r.mul_comm,r.add_assoc,
    r.mul_assoc,r.mul_add,r.add_cancel,fun e => absurd (r.inj e) (by decide : (1 : Nat) ≠ 0),
    r.le_iff,r.antisymm,r.total,fun e => (r.one_le_iff _).mpr e⟩

private theorem interpret (M : Str D)
    (hf : ∀ i, i ≠ 2 → i ≠ 3 → L.Fresh i) :
    ∃ P : D → D → Prop, ∀ σ, M.sat σ L ↔ P (σ 2) (σ 3) := by
  refine ⟨fun x y => ∃ τ, τ 2 = x ∧ τ 3 = y ∧ M.sat τ L,?_⟩
  intro σ
  refine ⟨fun h => ⟨σ,rfl,rfl,h⟩,?_⟩
  rintro ⟨τ,e,g,h⟩
  apply (M.sat_free L (σ := τ) ?_).mp h
  intro i hi
  by_cases i2 : i = 2
  · exact i2 ▸ e
  by_cases i3 : i = 3
  · exact i3 ▸ g
  exact (hi (hf i i2 i3)).elim

theorem original_expand {M : Str D} [Nonempty D] (hb : M.Models (originalBase L))
    (hf : ∀ i, i ≠ 2 → i ≠ 3 → L.Fresh i) :
    ∃ R : Ops D, M = R.graphs ∧ R.PlainRecursion ∧ R.len R.one = R.one ∧
      (∀ {x y : D}, R.le x y → R.le (R.len x) (R.len y)) ∧
      ∀ σ, R.graphs.sat σ L ↔ R.len (σ 2) = σ 3 := by
  obtain ⟨B,rfl,disc⟩ := functional (ringOps (M := M) (fun a ha => hb a (List.mem_cons_of_mem _ ha)))
  obtain ⟨P,hp⟩ := interpret B.graphs hf
  have laws := (sat_binary B P hp (fun _ => B.zero)).mp
    (hb (binary L) List.mem_cons_self _)
  obtain ⟨ht,hu,lt,lu,lz,lo,le,ld,lm⟩ := laws
  let R : Ops D := ⟨B,fun x => Classical.choose (lt x),fun y => Classical.choose (ht y),
    fun _ _ => B.zero⟩
  have len (x) : P x (R.len x) := Classical.choose_spec (lt x)
  have half (y) : Half B y (R.half y) := Classical.choose_spec (ht y)
  refine ⟨R,rfl,⟨disc,?_,lu _ _ _ (len _) lz,?_,?_⟩,?_,?_,?_⟩
  · intro x y
    exact ⟨fun e => e.symm ▸ half y,fun h => hu y _ _ h (half y)⟩
  · exact fun x n => lu _ _ _ (len _) (le x _ n (len x))
  · exact fun x => lu _ _ _ (len _) (ld x _ (len x))
  · rw [disc.succ_zero] at lo
    exact lu _ _ _ (len _) lo
  · exact fun {x y} h => lm _ _ _ _ h (len x) (len y)
  · intro σ
    exact (hp σ).trans ⟨fun h => lu _ _ _ (len _) h,fun e => e ▸ len _⟩

theorem expand {M : Str D} [Nonempty D] (hb : M.Models (extension L))
    (hf : ∀ i, i ≠ 2 → i ≠ 3 → L.Fresh i) :
    ∃ R : Ops D, M = R.graphs ∧ R.Basic ∧
      ∀ σ, R.graphs.sat σ L ↔ R.len (σ 2) = σ 3 := by
  obtain ⟨R,rfl,h,one,mono,len⟩ := original_expand (L := L)
    (M := M) (fun a ha => hb a (List.mem_cons_of_mem _ ha)) hf
  have shift := (MSP.sat_laws R.toOps (fun x y => R.len x = y) len (fun _ => R.zero)).mp
    (hb _ List.mem_cons_self _)
  let f := fun x y => Classical.choose (shift x y)
  refine ⟨R.withMSP f,rfl,⟨h.discrete,?_,h.half_iff,h.len_zero,one,h.len_even,h.len_odd,mono⟩,len⟩
  intro x y q
  have s := Classical.choose_spec (shift x y)
  exact ⟨s.2 q,by rintro rfl; exact s.1⟩

set_option maxHeartbeats 800000 in
theorem binary_closed (hf : ∀ j, j ≠ 2 → j ≠ 3 → L.Fresh j) (j : Nat) :
    (binary L).Fresh j := by
  simp only [binary,conj,total,single,lenZero,lenOne,lenEven,lenOdd,lenMono,lenAt,halfAt,
    Form.eq,ex,Form.Fresh,Atom.vars,List.mem_cons,List.not_mem_nil,or_false,not_or]
  by_cases h₂ : j = 2
  · subst j
    simp
  by_cases h₃ : j = 3
  · subst j
    simp
  simp [h₂,h₃,hf j h₂ h₃]
  omega
end SIT.FragPresentation
