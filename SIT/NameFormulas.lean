import SIT.NameDigits
import SIT.UniformLines
import SIT.Canonical

/-!
# Fixed arithmetic theorems for binary name certificates

A number denotes an ordinary variable word if decoding the number gives
a radix word satisfying Word.isName. Both the unary test and the two
digit relations have bounded definitions with the constants as parameters.
Their formulas for Hilbert proofs are specified simultaneously in every
model, including at inputs outside the standard cut.
-/

namespace SIT.NameFormulas
open Semantics RingOps.Word Form
open Param (Model Ctx)

def IsName (m : Model) (n : m.D) : Prop :=
  ∃ x : m.R.Word, x.code = n ∧ x.isName

def Digit (m : Model) (b : Bool) (n t : m.D) : Prop :=
  ∃ x : m.R.Word, x.code = n ∧ ∃ z : m.R.Word, z.code = t ∧ digitName b x z

section
open UniformB
variable {Γ : Ctx} {n t : Param.Fun Γ}

theorem name_bounded (k : Constants Γ) (hn : Num Γ n) :
    Pred Γ (fun m x => IsName m (n m x)) := by
  unfold IsName
  apply Pred.decode k hn
  intro Δ r e x hx
  exact hx.isName (k.lift e)

theorem digit_bounded (k : Constants Γ) (hn : Num Γ n) (ht : Num Γ t) (b : Bool) :
    Pred Γ (fun m x => Digit m b (n m x) (t m x)) := by
  unfold Digit
  apply Pred.decode k hn
  intro Δ r e x hx
  apply Pred.decode (k.lift e) (ht.lift e)
  intro Θ s f z hz
  exact (hx.lift f).digitName hz (k.lift (e.comp f)) b
end

section
open Param

private def args (xs : List Nat) : Ctx where
  X m := Val m.D
  names := xs
  sat _ σ x := ∀ i ∈ xs, σ i = x i
  localize h e := fun i hi => (e i hi).trans (h i hi)

private theorem arg {xs : List Nat} {i : Nat} (hi : i ∈ xs) :
    Num (args xs) (fun _ x => x i) := by
  intro y _
  refine ⟨Form.eq y i,trivial,?_,?_⟩
  · intro k hk
    have hy : k ≠ y := fun e => hk (List.mem_cons.mpr (.inl e))
    have hi' : k ≠ i := fun e => hk (List.mem_cons.mpr (.inr (e.symm ▸ hi)))
    simp [Form.eq,Fresh,Atom.vars,hy,hi']
  · intro m σ x h
    change σ y = σ i ↔ _
    rw [h i hi]

private theorem name_pred (i : Nat) : Pred (args [i]) (fun m σ => IsName m (σ i)) := by
  unfold IsName
  apply Pred.exWord
  intro Δ r e x hx
  exact (hx.code.eq ((arg (xs := [i]) (i := i) (by simp)).lift e)).and hx.isName

private theorem digit_pred (b : Bool) (i j : Nat) :
    Pred (args [i,j]) (fun m σ => Digit m b (σ i) (σ j)) := by
  unfold Digit
  apply Pred.exWord
  intro Δ r e x hx
  refine (hx.code.eq ((arg (xs := [i,j]) (i := i) (by simp)).lift e)).and ?_
  apply Pred.exWord
  intro Θ s f z hz
  exact (hz.code.eq ((arg (xs := [i,j]) (i := j) (by simp)).lift (e.comp f))).and
    ((hx.lift f).digitName hz b)

noncomputable def name (i : Nat) : Fm := Classical.choose (name_pred i)
noncomputable def digit (b : Bool) (i j : Nat) : Fm := Classical.choose (digit_pred b i j)

theorem name_wf (i : Nat) : (name i).WF := (Classical.choose_spec (name_pred i)).1
theorem digit_wf (b : Bool) (i j : Nat) : (digit b i j).WF :=
  (Classical.choose_spec (digit_pred b i j)).1

theorem name_fresh {i k : Nat} (hk : k ≠ i) : (name i).Fresh k :=
  (Classical.choose_spec (name_pred i)).2.1 k (by simp [args,hk])

theorem digit_fresh (b : Bool) {i j k : Nat} (hi : k ≠ i) (hj : k ≠ j) :
    (digit b i j).Fresh k :=
  (Classical.choose_spec (digit_pred b i j)).2.1 k (by simp [args,hi,hj])

theorem sat_name (m : Model) (σ : Val m.D) (i : Nat) :
    m.M.sat σ (name i) ↔ IsName m (σ i) :=
  (Classical.choose_spec (name_pred i)).2.2 m σ σ (fun _ _ => rfl)

theorem sat_digit (m : Model) (σ : Val m.D) (b : Bool) (i j : Nat) :
    m.M.sat σ (digit b i j) ↔ Digit m b (σ i) (σ j) :=
  (Classical.choose_spec (digit_pred b i j)).2.2 m σ σ (fun _ _ => rfl)
end

variable {m : Model} {a d v t : m.D} {b c : Bool}

theorem isName_code (x : m.R.Word) : IsName m x.code ↔ x.isName := by
  constructor
  · rintro ⟨y,e,h⟩
    exact (code_inj m.ind e) ▸ h
  · intro h
    exact ⟨x,rfl,h⟩

theorem digit_code (x z : m.R.Word) : Digit m b x.code z.code ↔ digitName b x z := by
  constructor
  · rintro ⟨y,e,u,f,h⟩
    rw [code_inj m.ind e,code_inj m.ind f] at h
    exact h
  · intro h
    exact ⟨x,rfl,z,rfl,h⟩

theorem IsName.total (ha : IsName m a) (b : Bool) : ∃ d, Digit m b a d := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨z,hz⟩ := digitName.total m.ind hx b
  exact ⟨z.code,(digit_code x z).mpr hz⟩

theorem Digit.typed (h : Digit m b a d) : IsName m d := by
  obtain ⟨_,_,z,e,hz⟩ := h
  exact ⟨z,e,hz.2.1⟩

theorem Digit.unique (h : Digit m b a d) (k : Digit m b a t) : d = t := by
  obtain ⟨x,rfl,z,rfl,hz⟩ := h
  obtain ⟨y,ey,u,rfl,hu⟩ := k
  rw [code_inj m.ind ey] at hu
  rw [hz.unique hu]

theorem Digit.injective (h : Digit m b a d) (k : Digit m c v d) : a = v ∧ b = c := by
  obtain ⟨x,rfl,z,rfl,hz⟩ := h
  obtain ⟨y,rfl,u,eu,hu⟩ := k
  rw [code_inj m.ind eu] at hu
  obtain ⟨e,f⟩ := hz.injective m.ind hu
  exact ⟨congrArg code e,f⟩

theorem Digit.standard (m : Model) (b : Bool) (i : Nat) :
    Digit m b (m.R.emb (Words.pack (Words.varWord i)))
      (m.R.emb (Words.pack (Words.varWord (2*i+b.toNat)))) := by
  rw [← m.R.word_code,← m.R.word_code,digit_code]
  exact digitName.standard m.ind m.R b i

theorem IsName.standard (m : Model) (i : Nat) :
    IsName m (m.R.emb (Words.pack (Words.varWord i))) := by
  rw [← m.R.word_code,isName_code]
  exact var_name m.ind m.R i

theorem IsName.anchor (m : Model) (n : Nat) :
    IsName m (m.R.emb n) ↔ StringArithmetic.IsVar n := by
  constructor
  · rintro ⟨x,e,h⟩
    exact (name_anchor m.ind e).mp h
  · intro h
    obtain ⟨i,rfl⟩ := (StringArithmetic.isVar_iff n).mp h
    exact IsName.standard m i

end SIT.NameFormulas

namespace SIT.NameFormulas
open Semantics Form
open Param (Model)

private theorem prove {A : Fm} (w : A.WF) (h : ∀ m : Model, m.M.Valid A) :
    Provable Arithmetic.base A := by
  apply Canon.complete w
  intro D nd M hb hi
  exact h ⟨D,M,ringOps hb,hi⟩

/-- The starting variables have numerical codes 17 and 272. -/
theorem name0 (i : Nat) :
    Provable Arithmetic.base (imp (Numeral.num i 17) (name i)) := by
  refine prove ⟨Numeral.wf _ _,name_wf i⟩ ?_
  intro m σ
  rw [Str.sat,m.R.toStandard.num_iff,sat_name m]
  intro e
  rw [e]
  exact IsName.standard m 0

theorem name1 (i : Nat) :
    Provable Arithmetic.base (imp (Numeral.num i 272) (name i)) := by
  refine prove ⟨Numeral.wf _ _,name_wf i⟩ ?_
  intro m σ
  rw [Str.sat,m.R.toStandard.num_iff,sat_name m]
  intro e
  rw [e]
  exact IsName.standard m 1

theorem digit_total (b : Bool) {i j : Nat} (hij : i ≠ j) :
    Provable Arithmetic.base (imp (name i) (ex j (digit b i j))) := by
  refine prove ⟨name_wf i,digit_wf b i j⟩ ?_
  intro m σ
  simp only [Str.sat, sat_name m, Str.sat_ex,sat_digit m,set_self,set_other hij]
  exact fun h => h.total b

theorem digit_typed (b : Bool) (i j : Nat) :
    Provable Arithmetic.base (imp (digit b i j) (name j)) := by
  refine prove ⟨digit_wf b i j,name_wf j⟩ ?_
  intro m σ
  rw [Str.sat,sat_digit m,sat_name m]
  exact fun h => h.typed

theorem digit_unique (b : Bool) (i j k : Nat) :
    Provable Arithmetic.base (imp (digit b i j) (imp (digit b i k) (Form.eq j k))) := by
  refine prove ⟨digit_wf b i j,digit_wf b i k,trivial⟩ ?_
  intro m σ
  rw [Str.sat,sat_digit m,Str.sat,sat_digit m]
  exact fun h k => h.unique k

/-- For unequal preceding names, every pair of digits gives unequal results. -/
theorem digit_ne (b c : Bool) (i j k l : Nat) :
    Provable Arithmetic.base (imp (neg (Form.eq i k))
      (imp (digit b i j) (imp (digit c k l) (neg (Form.eq j l))))) := by
  refine prove ⟨trivial,digit_wf b i j,digit_wf c k l,trivial⟩ ?_
  intro m σ
  simp only [Str.sat,Form.eq,Str.atomic,sat_digit m]
  intro hne h k e
  rw [e] at h
  exact hne (h.injective k).1

/-- Different last digits distinguish the names even without comparing parents. -/
theorem digit_disjoint {b c : Bool} (hbc : b ≠ c) (i j k l : Nat) :
    Provable Arithmetic.base (imp (digit b i j)
      (imp (digit c k l) (neg (Form.eq j l)))) := by
  refine prove ⟨digit_wf b i j,digit_wf c k l,trivial⟩ ?_
  intro m σ
  simp only [Str.sat,Form.eq,Str.atomic,sat_digit m]
  intro h k e
  rw [e] at h
  exact hbc (h.injective k).2

theorem digit_at_zero (b : Bool) (i j : Nat) :
    Provable Arithmetic.base (imp (Numeral.num i 17)
      (iff (digit b i j) (Numeral.num j (if b then 272 else 17)))) := by
  refine prove ⟨Numeral.wf _ _,digit_wf b i j,Numeral.wf _ _⟩ ?_
  intro m σ
  simp only [Str.sat,m.R.toStandard.num_iff,sat_digit m]
  intro e
  rw [e]
  have h : Digit m b (m.R.emb 17) (m.R.emb (if b then 272 else 17)) := by
    cases b
    · exact Digit.standard m false 0
    · exact Digit.standard m true 0
  exact ⟨fun k => k.unique h,fun he => he.symm ▸ h⟩

/-- Equality with the code of v₀ or v₁ is precisely a zero parent
and the corresponding digit. -/
theorem digit_test (b c : Bool) (i j : Nat) :
    Provable Arithmetic.base (imp (digit b i j)
      (iff (Numeral.num j (if c then 272 else 17))
        (if b = c then Numeral.num i 17 else neg (Form.eq i i)))) := by
  apply prove
  · refine ⟨digit_wf b i j,Numeral.wf _ _,?_⟩
    split
    · exact Numeral.wf _ _
    · exact trivial
  intro m σ
  have h : Digit m c (m.R.emb 17) (m.R.emb (if c then 272 else 17)) := by
    cases c
    · exact Digit.standard m false 0
    · exact Digit.standard m true 0
  rw [Str.sat,sat_digit m,Str.sat,m.R.toStandard.num_iff]
  intro hd
  by_cases he : b = c
  ·   rw [if_pos he]
      subst b
      rw [m.R.toStandard.num_iff]
      constructor
      · intro e
        rw [e] at hd
        exact (hd.injective h).1
      · intro e
        rw [e] at hd
        exact hd.unique h
  ·   rw [if_neg he]
      constructor
      · intro e
        rw [e] at hd
        exact False.elim (he (hd.injective h).2)
      · exact fun he => False.elim (he rfl)

end SIT.NameFormulas
