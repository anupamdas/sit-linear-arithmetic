import SIT.FragGBindTree

/-! # Exact guard patterns on arbitrary, possibly nonstandard, words -/
namespace SIT.FragNode.GBind
open Words FragLengthGraph FragScan FragPresentation FragCheck.Pattern
open FragPresentation.GuardWord (Active Arg matchesE env)
open ModelSchema.Expr
open FragTable (Model)
noncomputable section
variable {m : Model} {x a b g : m.R.Word} {ρ : Nat → m.R.Word} {t : Tree}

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

theorem Valid.active {j : Nat} (h : Valid t ρ) (hj : j ∈ t.used) : Active (ρ j) := by
  by_cases e : j = 0
  · exact e.symm ▸ h.1
  · exact (h.2 j hj e).1

private theorem plus (d : Tok) (x a b : m.R.Word) :
    matchesE x a b g (.tag d (.cat (.cat (.arg 1) (.arg 2)) (.arg 0))) ↔
      g = m.R.word [d] ⋄ a ⋄ b ⋄ x := by
  change g = m.R.word [d] ⋄ (a ⋄ b) ⋄ x ↔ _
  rw [assoc]

private theorem halve :
    matchesE x a a g GuardWord.half ↔
      g = m.R.word [.all] ⋄ m.R.word (varWord 4) ⋄ m.R.word [.imp] ⋄
        (m.R.word [.add] ⋄ x ⋄ x ⋄ m.R.word (varWord 4)) ⋄
        m.R.word [.imp] ⋄ (m.R.word [.neg] ⋄ m.R.word [.eq] ⋄ m.R.word (varWord 4) ⋄ a) ⋄
        m.R.word [.succ] ⋄ m.R.word (varWord 4) ⋄ a := by
  change g = m.R.word [.all] ⋄ m.R.word (varWord 4) ⋄ m.R.word [.imp] ⋄
    (m.R.word [.add] ⋄ (x ⋄ x) ⋄ m.R.word (varWord 4)) ⋄ _ ↔ _
  rw [assoc x x]
  rfl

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
    have hu (hj : 1 ∈ t.used) (u : GuardWord.Unary lengthF (ρ 0) (ρ 1) (t.eval ρ)) :
        Guard lengthF (ρ 0) (t.eval ρ) :=
      ⟨h.1,Or.inr ⟨_,Tree.occurs hj,h.2 _ hj (by decide),Or.inl u⟩⟩
    have hv (hj : 1 ∈ t.used) (hk : 2 ∈ t.used)
        (v : GuardWord.Binary lengthF (ρ 0) (ρ 1) (ρ 2) (t.eval ρ)) :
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
end SIT.FragNode.GBind
