import SIT.FragUCompile
import SIT.FragUBinary
import SIT.FragLengthGraph
import SIT.FragUOrdinary

/-!
# Uniform graph extraction, with the original two input slots

Compilation initially reserves 2 and 3 for length evaluation. The
resulting graph binds the functional inputs to 5 and 6 and closes
unused parameters. The proof of independence of the other inputs is
semantic on arbitrary assignments, before closing them syntactically.
-/
namespace SIT.FragU
open FragBuss FragTable FragPresentation FragLengthGraph Semantics Form

theorem cleanLength : Clean lengthF :=
  ⟨length_wf,length_omit,length_fresh⟩

theorem meansLength (m : Model) : Means m.O lengthF :=
  length_sat m.h (Nat.le_refl _)

noncomputable section

abbrev Relation := ∀ m : Model, m.D → m.D → Prop
def Exact (P : Relation) (a : Fm) :=
  ∀ (m : Model) (σ : Val m.D), m.M.sat σ a ↔ P m (σ 3) (σ 2)

def close : List Nat → Fm → Fm
  | [], a => a
  | j::js, a => if j = 2 ∨ j = 3 then close js a else all j (close js a)

variable {P : Relation} {a : Fm} {j : Nat}

theorem close_wf (w : a.WF) (l : List Nat) : (close l a).WF := by
  induction l with
  | nil => exact w
  | cons i l ih => rw [close]; split <;> exact ih

theorem close_fresh (h2 : j ≠ 2) (h3 : j ≠ 3) (l : List Nat)
    (h : j ∈ l ∨ a.Fresh j) : (close l a).Fresh j := by
  induction l with
  | nil => exact h.resolve_left (by simp)
  | cons i l ih =>
    rw [close]
    by_cases e : j = i
    · subst i
      simp [h2,h3,Fresh]
    simp only [List.mem_cons,e,false_or] at h
    split
    · exact ih h
    · exact Or.inr (ih h)

theorem Exact.close_all (h : Exact P a) (l : List Nat) : Exact P (close l a) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    rw [close]
    split
    · exact ih
    · rename_i e
      have hi := not_or.mp e
      intro m σ
      simp only [Str.sat,ih m,set_other (Ne.symm hi.1),set_other (Ne.symm hi.2)]
      exact ⟨fun g => g (σ i),fun g _ => g⟩

def place (a : Fm) := all 5 (imp (Form.eq 5 3) (all 6 (imp (Form.eq 6 2) a)))

def env (i : Nat) := if i = 0 then 5 else 6

theorem placed (h : ∀ (m : Model) (σ : Val m.D), m.M.sat σ a ↔ P m (σ 5) (σ 6)) :
    Exact P (place a) := by
  intro m σ
  simp only [place,Form.eq,Str.sat,Str.atomic,h m,set_self,set_other (by decide : 3 ≠ 5),
    set_other (by decide : 2 ≠ 5),set_other (by decide : 2 ≠ 6),set_other (by decide : 5 ≠ 6)]
  exact ⟨fun g => g _ rfl _ rfl,by rintro g _ rfl _ rfl; exact g⟩

/-- One graph, on ordinary Fm syntax, working in all positive models. -/
theorem graph (P : Relation) {f : Formula} (hb : f.bounded = true)
    (h : ∀ m, DefinesTwo m.O (P m) f) : ∃ t : Graph.Test, Exact P t.check := by
  have e : Below 7 env := by
    refine ⟨by decide,?_⟩
    intro i
    unfold env
    split <;> decide
  obtain ⟨a,_,wa,_,v⟩ := Compiler.compile cleanLength meansLength f hb e
  have w : (place a).WF := ⟨trivial,trivial,wa⟩
  have d : Exact P (place a) := placed fun m σ => (v m σ).trans ((h m).2 (σ ∘ env))
  refine ⟨⟨_,close_wf w (place a).vars,?_⟩,d.close_all _⟩
  intro i hi hj
  apply close_fresh hi hj
  exact Classical.or_iff_not_imp_left.mpr Form.fresh_of_not_mem_vars

structure Representation (P : Relation) where
  test : Graph.Test
  functional : Formula
  reads : Exact P test.check
  bounded : functional.bounded = true
  correct : ∀ m, DefinesTwo m.O (P m) functional

theorem representable (P : Relation) (h : Pred twoInputs (fun m x => P m x.1 x.2)) :
    Nonempty (Representation P) := by
  obtain ⟨f,hf,g⟩ := binary P h
  obtain ⟨t,v⟩ := graph P hf g
  exact ⟨t,f,v,hf,g⟩

/-- Selection includes correctness for *every* input of every model.
The level and length graph are fixed before selecting a witness. -/
def ordinary (L : Fm) (i : Nat) : Representation (Checker.check L i) :=
  Classical.choice (representable _ (Checker.proof L i firstInput secondInput))

end
end SIT.FragU
