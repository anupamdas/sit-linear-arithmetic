import Bridge.NodeRule
import SIT.SharpMatrixLaws
import SIT.AuxCode

/-! # The nine printed instruction guards with symbolic name arguments -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open Words FragLengthGraph  Grammar
open Syntax.GuardTests (Active Arg)

noncomputable section

inductive Tree
  | input (j : Nat)
  | lit (j : Nat)
  | fixed (B : Fm)
  | one (d : Tok) (a : Tree)
  | two (d : Tok) (a b : Tree)
  | three (d : Tok) (a b c : Tree)
  deriving DecidableEq

def Tree.eval {m : World} (ρ : Nat → m.R.Word) : Tree → m.R.Word
  | .input j => ρ j
  | .lit j => m.R.word (varWord j)
  | .fixed B => m.R.word (word B)
  | .one d a => m.R.word [d] ⋄ a.eval ρ
  | .two d a b => m.R.word [d] ⋄ a.eval ρ ⋄ b.eval ρ
  | .three d a b c => m.R.word [d] ⋄ a.eval ρ ⋄ b.eval ρ ⋄ c.eval ρ

def Tree.used : Tree → List Nat
  | .input j => [j]
  | .lit _ | .fixed _ => []
  | .one _ a => a.used
  | .two _ a b => a.used ++ b.used
  | .three _ a b c => a.used ++ b.used ++ c.used

def Tree.wf (i : Bool) : Tree → Bool
  | .input _ | .lit _ => !i
  | .fixed _ => i
  | .one d a => i && decide (d ∈ formTags) &&
      match slots d with
      | [j] => a.wf j
      | _ => false
  | .two d a b => i && decide (d ∈ formTags) &&
      match slots d with
      | [j,k] => a.wf j && b.wf k
      | _ => false
  | .three d a b c => i && decide (d ∈ formTags) &&
      match slots d with
      | [j,k,l] => a.wf j && b.wf k && c.wf l
      | _ => false

def Valid {m : World} (t : Tree) (ρ : Nat → m.R.Word) :=
  Active (ρ 0) ∧ ∀ j ∈ t.used, j ≠ 0 → Arg (ρ 0) (ρ j)

def size (a x : Tree) : Tree :=
  .two .all (.lit 2) (.two .imp (.two .eq (.lit 2) a)
    (.two .all (.lit 3) (.two .imp (.two .eq (.lit 3) x) (.fixed lengthF))))

def half : Tree :=
  .two .all (.lit 4) (.two .imp (.three .add (.input 0) (.input 0) (.lit 4))
    (.two .imp (.one .neg (.two .eq (.lit 4) (.input 1))) (.two .succ (.lit 4) (.input 1))))

def sharp : Tree :=
  .two .all (.lit 4) (.two .imp (size (.input 1) (.lit 4)) (.two .le (.input 0) (.lit 4)))

def shift : Tree :=
  .two .all (.lit 3) (.two .imp (.two .eq (.lit 3) (.input 2))
    (.two .all (.lit 2) (.two .imp (.two .eq (.lit 2) (.input 1))
      (.two .all (.lit 4) (.two .imp (.two .eq (.lit 4) (.input 0))
        (.fixed (FragPresentation.MSP.matrix lengthF)))))))

def patterns : List Tree :=
  [.one .zero (.input 0),.two .eq (.input 1) (.input 0),.two .succ (.input 1) (.input 0),
    half,size (.input 1) (.input 0),sharp,
    .three .add (.input 1) (.input 2) (.input 0),
    .three .mul (.input 1) (.input 2) (.input 0),shift]

omit [View] in
theorem wf {t : Tree} (h : t ∈ patterns) : t.wf true = true := by
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end
end SIT.Sharp.Recast.Node.Bind

namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open Words

/-- External indexing needed for completeness with auxiliary letters. -/
def Tree.encode : Tree → Fm
  | .input i => .atom (.zero i)
  | .lit i => .atom (.eq i i)
  | .fixed B => .iff B B
  | .one d a => .all (digit d) a.encode
  | .two d a b => .bd (digit d) 0 (.imp a.encode b.encode)
  | .three d a b c => .neg (.bd (digit d) 0 (.imp a.encode (.imp b.encode c.encode)))

omit [View] in
theorem Tree.encode_inj {t u : Tree} (e : t.encode = u.encode) : t = u := by
  induction t generalizing u with
  | input | lit | fixed => cases u <;> simp_all [encode]
  | one d a ih =>
    cases u <;> simp [encode] at e ⊢
    exact ⟨digit_inj e.1,ih e.2⟩
  | two d a b ih ig =>
    cases u <;> simp [encode] at e ⊢
    exact ⟨digit_inj e.1,ih e.2.1,ig e.2.2⟩
  | three d a b c ih ig ik =>
    cases u <;> simp [encode] at e ⊢
    exact ⟨digit_inj e.1,ih e.2.1,ig e.2.2.1,ik e.2.2.2⟩

instance Tree.index : Aux.Index Tree where
  number t := Words.code t.encode
  inj h := Tree.encode_inj (Words.code_inj h)

end SIT.Sharp.Recast.Node.Bind


/-! # Exact guard patterns on arbitrary, possibly nonstandard, words -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open Words FragLengthGraph FragCheck.Pattern
open Syntax (Guard)
open Syntax.GuardTests (Active Arg matchesE env)
open ModelSchema.Expr

noncomputable section
variable {m : World} {x a b g : m.R.Word} {ρ : Nat → m.R.Word} {t : Tree}

omit [View] in
theorem Tree.occurs {j : Nat} (h : j ∈ t.used) :
    Occurs m.stream (ρ j) (t.eval ρ) := by
  induction t with
  | input i =>
    obtain rfl := List.mem_singleton.mp h
    exact Occurs.self _ _
  | lit | fixed => simp [used] at h
  | one d a ih => exact (ih h).right _
  | two d a b ih ig =>
    rcases List.mem_append.mp h with h|h
    · exact ((ih h).left _).right _
    · exact ((ig h).right _).right _
  | three d a b c ih ig ik =>
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · exact ((ih h).left _).right _
      · exact (((ig h).left _).right _).right _
    · exact (((ik h).right _).right _).right _

omit [View] in
theorem Valid.active {j : Nat} (h : Valid t ρ) (hj : j ∈ t.used) : Active (ρ j) := by
  by_cases e : j = 0
  · exact e.symm ▸ h.1
  · exact (h.2 j hj e).1

omit [View] in
private theorem plus (d : Tok) (x a b : m.R.Word) :
    matchesE x a b g (.tag d (.cat (.cat (.arg 1) (.arg 2)) (.arg 0))) ↔
      g = m.R.word [d] ⋄ a ⋄ b ⋄ x := by
  change g = m.R.word [d] ⋄ (a ⋄ b) ⋄ x ↔ _
  rw [assoc]

omit [View] in
private theorem halve :
    matchesE x a a g Syntax.GuardTests.half ↔
      g = m.R.word [.all] ⋄ m.R.word (varWord 4) ⋄ m.R.word [.imp] ⋄
        (m.R.word [.add] ⋄ x ⋄ x ⋄ m.R.word (varWord 4)) ⋄
        m.R.word [.imp] ⋄ (m.R.word [.neg] ⋄ m.R.word [.eq] ⋄ m.R.word (varWord 4) ⋄ a) ⋄
        m.R.word [.succ] ⋄ m.R.word (varWord 4) ⋄ a := by
  change g = m.R.word [.all] ⋄ m.R.word (varWord 4) ⋄ m.R.word [.imp] ⋄
    (m.R.word [.add] ⋄ (x ⋄ x) ⋄ m.R.word (varWord 4)) ⋄ _ ↔ _
  rw [assoc x x]
  rfl

omit [View] in
theorem guard_iff :
    Guard lengthF x g ↔ ∃ t ∈ patterns, ∃ ρ : Nat → m.R.Word,
      ρ 0 = x ∧ Valid t ρ ∧ g = t.eval ρ := by
  constructor
  · rintro ⟨hx,h|⟨a,_,ha,u|⟨b,_,hb,v⟩⟩⟩
    · exact ⟨.one .zero (.input 0),by simp [patterns],env x x x,rfl,
        ⟨hx,by simp [Tree.used]⟩,h⟩
    · have good (t : Tree) (bound : ∀ j ∈ t.used, j ≠ 0 → j = 1) :
          Valid t (env x a a) := by
        refine ⟨hx,?_⟩
        intro j hj ne
        rw [bound j hj ne]
        exact ha
      rcases u with h|h|h|h|h
      · exact ⟨.two .eq (.input 1) (.input 0),by simp [patterns],env x a a,rfl,
          good _ (by simp [Tree.used]),h⟩
      · exact ⟨.two .succ (.input 1) (.input 0),by simp [patterns],env x a a,rfl,
          good _ (by simp [Tree.used]),h⟩
      · exact ⟨half,by simp [patterns],env x a a,rfl,
          good _ (by simp [half,Tree.used]),halve.mp h⟩
      · exact ⟨size (.input 1) (.input 0),by simp [patterns],env x a a,rfl,
          good _ (by simp [size,Tree.used]),h⟩
      · exact ⟨sharp,by simp [patterns],env x a a,rfl,
          good _ (by simp [sharp,size,Tree.used]),h⟩
    · have good (d : Tok) : Valid (.three d (.input 1) (.input 2) (.input 0)) (env x a b) := by
        refine ⟨hx,?_⟩
        intro j hj ne
        simp [Tree.used,ne] at hj
        rcases hj with rfl|rfl
        · exact ha
        · exact hb
      rcases v with h|h|h
      · exact ⟨.three .add (.input 1) (.input 2) (.input 0),by simp [patterns],env x a b,rfl,
          good _,(plus .add x a b).mp h⟩
      · exact ⟨.three .mul (.input 1) (.input 2) (.input 0),by simp [patterns],env x a b,rfl,
          good _,(plus .mul x a b).mp h⟩
      · refine ⟨shift,by simp [patterns],env x a b,rfl,⟨hx,?_⟩,h⟩
        intro j hj ne
        simp [shift,Tree.used,ne] at hj
        rcases hj with rfl|rfl
        · exact hb
        · exact ha
  · rintro ⟨t,ht,ρ,rfl,h,rfl⟩
    have hu (hj : 1 ∈ t.used) (u : Syntax.GuardTests.Unary lengthF (ρ 0) (ρ 1) (t.eval ρ)) :
        Guard lengthF (ρ 0) (t.eval ρ) :=
      ⟨h.1,Or.inr ⟨_,Tree.occurs hj,h.2 _ hj (by decide),Or.inl u⟩⟩
    have hv (hj : 1 ∈ t.used) (hk : 2 ∈ t.used)
        (v : Syntax.GuardTests.Binary lengthF (ρ 0) (ρ 1) (ρ 2) (t.eval ρ)) :
        Guard lengthF (ρ 0) (t.eval ρ) :=
      ⟨h.1,Or.inr ⟨_,Tree.occurs hj,h.2 _ hj (by decide),
        Or.inr ⟨_,Tree.occurs hk,h.2 _ hk (by decide),v⟩⟩⟩
    simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨h.1,Or.inl rfl⟩
    · exact hu (by decide) (Or.inl rfl)
    · exact hu (by decide) (Or.inr (Or.inl rfl))
    · exact hu (by decide) (Or.inr (Or.inr (Or.inl (halve.mpr rfl))))
    · exact hu (by decide) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact hu (by decide) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact hv (by decide) (by decide) (Or.inl ((plus .add _ _ _).mpr rfl))
    · exact hv (by decide) (by decide) (Or.inr (Or.inl ((plus .mul _ _ _).mpr rfl)))
    · exact hv (by decide) (by decide) (Or.inr (Or.inr rfl))

end
end SIT.Sharp.Recast.Node.Bind
