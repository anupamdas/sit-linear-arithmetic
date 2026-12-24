import SIT.Within
import SIT.DistributeModel
import SIT.ScanSize

/-!
# Naming the fixed constants and a storage bound

Indices 2 and 3 are the target and proof codes, as in Graph.Test.
The following seventeen parameters are 0 through 16. Variable 21
names a bound computed from the proof code. Every parameter is
eliminated by its arithmetic graph, preserving exact semantics at
all elements of all models.
-/

namespace SIT.UniformB
open Semantics Form
open Param (Model Ctx Fun Proj Ext)

abbrev Limit := ∀ m : Model, m.D → m.D

/-- The two inputs and the first n fixed numerals. -/
def inputs (n : Nat) : Ctx where
  X m := m.D × m.D
  names := List.range' 2 (n+2)
  sat m σ x := σ 2 = x.1 ∧ σ 3 = x.2 ∧ ∀ i < n, σ (4+i) = m.R.emb i
  localize h e := ⟨(e 2 (by simp <;> omega)).trans h.1, (e 3 (by simp <;> omega)).trans h.2.1,
    fun i hi => (e (4+i) (by simp <;> omega)).trans (h.2.2 i hi)⟩

def capped (T : Limit) : Ctx where
  X m := m.D × m.D
  names := 21 :: (inputs 17).names
  sat m σ x := (inputs 17).sat m σ x ∧ σ 21 = T m x.2
  localize h e := ⟨(inputs 17).localize h.1 (fun i hi => e i (.tail _ hi)),
    (e 21 (.head _)).trans h.2⟩

variable {T : Limit}

theorem capped.first (T : Limit) : Num (capped T) (fun _ x => x.1) :=
  ⟨2,by simp [capped,inputs],by decide,fun _ _ _ h => h.1.1⟩

theorem capped.second (T : Limit) : Num (capped T) (fun _ x => x.2) :=
  ⟨3,by simp [capped,inputs],by decide,fun _ _ _ h => h.1.2.1⟩

theorem capped.limit (T : Limit) : Num (capped T) (fun m x => T m x.2) :=
  ⟨21,by simp [capped,inputs],by decide,fun _ _ _ h => h.2⟩

theorem capped.num (T : Limit) (i : Nat) (hi : i ≤ 16) :
    Num (capped T) (fun m _ => m.R.emb i) :=
  ⟨4+i,by simp [capped,inputs]; omega,by omega,fun _ _ _ h => h.1.2.2 i (by omega)⟩

theorem capped.k (T : Limit) : Constants (capped T) :=
  ⟨num T 0 (by decide),num T 1 (by decide),num T 2 (by decide),
   num T 15 (by decide),num T 16 (by decide),num T 13 (by decide)⟩

theorem capped.impTag (T : Limit) : WNum (capped T) (fun m _ => m.R.word [.imp]) :=
  ⟨(k T).sixteen, num T 8 (by decide)⟩

theorem capped.allTag (T : Limit) : WNum (capped T) (fun m _ => m.R.word [.all]) :=
  ⟨(k T).sixteen, num T 11 (by decide)⟩

/-- Uniform first-order graph for an arithmetic parameter. -/
def ComputableLimit (T : Limit) : Prop :=
  Param.Num (inputs 17) (fun m x => T m x.2)

theorem ComputableLimit.const (n : Nat) : ComputableLimit (fun m _ => m.R.emb n) :=
  Param.Num.const _ _

theorem ComputableLimit.input : ComputableLimit (fun _ p => p) := by
  intro y _
  refine ⟨Form.eq y 3,trivial,?_,?_⟩
  · intro i hi
    have h3 : i ≠ 3 := by rintro rfl; exact hi (.tail _ (show 3 ∈ (inputs 17).names by decide))
    have hy : i ≠ y := by rintro rfl; exact hi (.head _)
    simp [Form.eq,Fresh,Atom.vars,h3,hy]
  · intro m σ x hx
    change σ y = σ 3 ↔ _
    rw [hx.2.1]

theorem ComputableLimit.add {S : Limit} (h : ComputableLimit T) (g : ComputableLimit S) :
    ComputableLimit (fun m p => m.R.addFn (T m p) (S m p)) := Param.Num.add h g

theorem ComputableLimit.mul {S : Limit} (h : ComputableLimit T) (g : ComputableLimit S) :
    ComputableLimit (fun m p => m.R.mulFn (T m p) (S m p)) := Param.Num.mul h g

theorem ComputableLimit.power (h : ComputableLimit T) (n : Nat) :
    ComputableLimit (fun m p => Scan.power m (T m p) n) := by
  induction n with
  | zero => exact const 1
  | succ n ih => exact ih.mul h

def scanLimit : Limit := fun m p => m.R.mulFn (m.R.emb 256) (Scan.power m p 12)

theorem scanLimit_computable : ComputableLimit scanLimit :=
  (ComputableLimit.const 256).mul (ComputableLimit.input.power 12)

/-- Remove one standard numeral parameter. -/
private theorem eliminateOne (n : Nat) {p : ∀ m : Model, m.D × m.D → Prop}
    (h : Param.Pred (inputs (n+1)) p) : Param.Pred (inputs n) p := by
  obtain ⟨a,w,v,t⟩ := h
  refine ⟨all (4+n) (imp (Numeral.num (4+n) n) a), ⟨Numeral.wf _ _,w⟩,?_,?_⟩
  · intro i hi
    by_cases e : i = 4+n
    · exact .inl e
    exact .inr ⟨Numeral.fresh _ e, v _ (by simp [inputs] at hi ⊢; omega)⟩
  · intro m σ x hx
    have g : (inputs (n+1)).sat m (set σ (4+n) (m.R.emb n)) x := by
      have hs := Ctx.update hx (i := 4+n) (by simp [inputs]; omega) (m.R.emb n)
      refine ⟨hs.1,hs.2.1,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
      · exact hs.2.2 i hlt
      · exact set_self ..
    simp only [Str.sat, m.R.toStandard.num_iff, set_self]
    constructor
    · exact fun f => (t _ _ _ g).mp (f _ rfl)
    · rintro f _ rfl; exact (t _ _ _ g).mpr f

private theorem eliminateAll (n : Nat) {p : ∀ m : Model, m.D × m.D → Prop}
    (h : Param.Pred (inputs n) p) : Param.Pred (inputs 0) p := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (eliminateOne n h)

theorem Pred.eliminate {p : ∀ m : Model, m.D × m.D → Prop}
    (h : Pred (capped T) p) (ht : ComputableLimit T) : Param.Pred (inputs 0) p := by
  obtain ⟨a,b,_,v,t⟩ := h
  obtain ⟨g,w,f,s⟩ := ht 21 (by decide)
  apply eliminateAll 17
  refine ⟨all 21 (Form.imp g a),⟨w,bounded_wf b⟩,?_,?_⟩
  · intro i hi
    by_cases hi' : i = 21
    · exact .inl hi'
    have hmem : i ∉ 21 :: (inputs 17).names := by simp [hi,hi']
    exact .inr ⟨f i hmem,v i hmem⟩
  · intro m σ x hx
    have valid (d : m.D) := Ctx.update hx (i := 21) (by decide) d
    change (∀ d, m.M.sat (set σ 21 d) g → m.M.sat (set σ 21 d) a) ↔ _
    constructor
    · intro hh
      have he := set_self σ 21 (T m x.2)
      exact (t _ _ _ ⟨valid _,he⟩).mp (hh _ ((s _ _ _ (valid _)).mpr he))
    · intro hp d hd
      exact (t _ _ _ ⟨valid d,(s _ _ _ (valid d)).mp hd⟩).mpr hp

end SIT.UniformB
