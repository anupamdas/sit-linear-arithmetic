import SIT.FragAdmission

/-!
# Soundness of the guard-based induction grammar

Compile guards into functional terms in a finite environment of variables.
A deterministic guard substitutes its expression. A sharp guard introduces
a fresh bounded variable with a length bound. For an ordinary bound y we
write the term for y plus zero so that even a substituted length term is
counted at the ordinary rank. Thus the translation preserves both ranks
exactly, including in negative occurrences.
-/

namespace SIT.FragPresentation
open FragBuss FragRank Semantics
variable {D : Type} {R : Ops D} {L : Fm}

private def Available (ρ : Val Term) (k : Nat) :=
  ∀ i j, k ≤ j → (ρ i).omits j = true

private def assign (R : Ops D) (ρ : Val Term) (σ : Val D) : Val D :=
  fun i => R.eval σ (ρ i)

private theorem fresh_var {ρ : Val Term} {k : Nat} (h : Available ρ k) (x : Nat) :
    Available (set ρ x (.var k)) (k+1) := by
  intro i j le
  by_cases e : i = x
  · subst i
    simp [Term.omits,show j ≠ k by omega]
  · rw [set_other e]
    exact h _ _ (by omega)

private theorem assign_var {ρ : Val Term} {k : Nat} (h : Available ρ k)
    (R : Ops D) (σ : Val D) (x : Nat) (v : D) :
    assign R (set ρ x (.var k)) (set σ k v) = set (assign R ρ σ) x v := by
  funext i
  by_cases e : i = x
  · subst i
    simp [assign,Ops.eval]
  · simp only [assign,set_other e,R.eval_set _ _ _ _ (h _ _ (Nat.le_refl _))]

private theorem fresh_expr {ρ : Val Term} {k : Nat} (h : Available ρ k) (x : Nat)
    (o : Instr) : Available (set ρ x (o.expr ρ)) k := by
  intro i j le
  by_cases e : i = x
  · subst i
    rw [set_self]
    cases o <;> simp [Instr.expr,Term.omits,fun s => h s j le]
  · rw [set_other e]
    exact h _ _ le

private theorem assign_expr (R : Ops D) (ρ : Val Term) (σ : Val D) (x : Nat) (o : Instr) :
    assign R (set ρ x (o.expr ρ)) σ =
      set (assign R ρ σ) x (R.eval (assign R ρ σ) (o.expr .var)) := by
  funext i
  by_cases e : i = x
  · subst i
    simp only [assign,set_self]
    cases o <;> rfl
  · simp only [assign,set_other e]

private def atomAt (ρ : Val Term) : Atom → Formula
  | .eq x y => .eq (ρ x) (ρ y)
  | .zero x => .eq (ρ x) .zero
  | .succ x y => .eq (.succ (ρ x)) (ρ y)
  | .add x y z => .eq (.add (ρ x) (ρ y)) (ρ z)
  | .mul x y z => .eq (.mul (ρ x) (ρ y)) (ρ z)
  | .le x y => .le (ρ x) (ρ y)

theorem compile_guarded (hb : R.Basic) (hl : Means R L) {a : Fm} {r : Ranks}
    (hr : rank L a = some r) {ρ : Val Term} {k : Nat}
    (fr : ∀ i j, k ≤ j → (ρ i).omits j = true) :
    ∃ b : Formula, b.bounded = true ∧ b.rank = r ∧
      ∀ σ, R.graphs.sat (fun i => R.eval σ (ρ i)) a ↔ R.sat σ b := by
  change Available ρ k at fr
  change ∃ b : Formula, b.bounded = true ∧ b.rank = r ∧
      ∀ σ, R.graphs.sat (assign R ρ σ) a ↔ R.sat σ b
  induction a using rank.induct L generalizing r ρ k with
  | case1 a =>
    simp only [rank,Option.some.injEq] at hr
    subst r
    exact ⟨atomAt ρ a,by cases a <;> rfl,by cases a <;> rfl,fun _ => by cases a <;> rfl⟩
  | case2 a ih =>
    cases e : rank L a with
    | none => simp [rank,e] at hr
    | some u =>
      simp [rank,e] at hr
      obtain ⟨b,hb',rb,db⟩ := ih e fr
      exact ⟨.neg b,hb',by rw [Formula.rank,rb,hr],fun σ => not_congr (db σ)⟩
  | case3 a b ia ib | case4 a b ia ib =>
    cases e : rank L a <;> cases f : rank L b <;>
      simp [rank,rank.returnArrow,rank.returnIff,e,f] at hr
    obtain ⟨u,bu,ru,du⟩ := ia e fr
    obtain ⟨v,bv,rv,dv⟩ := ib f fr
    first
    | exact ⟨.imp u v,by simp [Formula.bounded,bu,bv],by rw [Formula.rank,ru,rv,hr],
        fun σ => by simp only [Str.sat,Ops.sat,du,dv]⟩
    | exact ⟨.iff u v,by simp [Formula.bounded,bu,bv],by rw [Formula.rank,ru,rv,hr],
        fun σ => by simp only [Str.sat,Ops.sat,du,dv]⟩
  | case5 => simp [rank] at hr
  | case6 x y a xy ih =>
    cases e : rank L a with
    | none => simp [rank,xy,e] at hr
    | some u =>
      simp [rank,xy,e] at hr
      obtain ⟨b,bb,rb,db⟩ := ih e (fresh_var fr x)
      have fresh := fr y k (Nat.le_refl _)
      refine ⟨.ball k (.add (ρ y) .zero) b,
        by simp [Formula.bounded,bb,Term.omits,fresh],
        by simp [Formula.rank,Term.sharp,rb,hr],?_⟩
      intro σ
      rw [Str.sat,Ops.sat]
      apply forall_congr'
      intro d
      rw [set_other (Ne.symm xy),Ops.eval,Ops.eval,R.eval_set _ _ _ _ fresh,
        hb.discrete.add_zero,← db,assign_var fr]
      exact Iff.rfl
  | case7 x g a test ih =>
    obtain ⟨o,eo⟩ := Option.isSome_iff_exists.mp test
    obtain ⟨ok,rfl⟩ := Instr.read_iff.mp eo
    change rank L (bind L x o a) = some r at hr
    rw [rank_bind ok] at hr
    cases many : o.many with
    | false =>
      obtain ⟨b,bb,rb,db⟩ := ih hr (fresh_expr fr x o)
      refine ⟨b,bb,rb,?_⟩
      intro σ
      rw [← db,assign_expr]
      exact (sat_bind hb hl ok a _).trans (by simp only [many,Bool.false_eq_true,ite_false])
    | true =>
      have sharp : ∃ y, o = .sharp y := by
        cases o <;> simp [Instr.many] at many ⊢
      obtain ⟨y,rfl⟩ := sharp
      obtain ⟨b,bb,rb,db⟩ := ih hr (fresh_var fr x)
      have fresh := fr y k (Nat.le_refl _)
      refine ⟨.ball k (.len (ρ y)) b,
        by simp [Formula.bounded,bb,Term.omits,fresh],
        by simp [Formula.rank,Term.sharp,rb],?_⟩
      intro σ
      refine (sat_bind hb hl ok a _).trans ?_
      simp only [many,ite_true,Ops.sat,Instr.expr,Ops.eval]
      apply forall_congr'
      intro d
      rw [R.eval_set _ _ _ _ fresh,← db,assign_var fr]
      exact Iff.rfl
  | case8 x g a test => simp [rank,test] at hr
  | case9 x a no =>
    cases a <;> simp [rank] at hr
    exact (no _ _ rfl).elim

private theorem index_limit (l : List Nat) : ∃ k, ∀ i ∈ l, i < k := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons j l ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨max (j+1) k,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · omega
    · exact Nat.lt_of_lt_of_le (h i m) (Nat.le_max_right ..)

/-- Every admitted matrix is represented by a functional formula with
the same two ranks, uniformly for all assignments. -/
theorem admitted_matrix {i : Nat} (hb : R.Basic) (hl : Means R L) {a : Fm}
    (ha : admits L i a = true) :
    ∃ b : Formula, b.test i = true ∧ rank L a = some b.rank ∧
      ∀ σ, R.graphs.sat σ a ↔ R.sat σ b := by
  obtain ⟨r,hr,le⟩ := admits_iff.mp ha
  obtain ⟨k,hk⟩ := index_limit a.vars
  let ρ : Val Term := fun x => if x < k then .var x else .zero
  have fr : Available ρ k := by
    intro x y hy
    unfold ρ
    split
    · simp [Term.omits,show y ≠ x by omega]
    · rfl
  obtain ⟨b,bb,rb,db⟩ := compile_guarded hb hl hr fr
  subst r
  refine ⟨b,Formula.test_iff.mpr ⟨bb,le⟩,hr,?_⟩
  intro σ
  refine Iff.trans (R.graphs.sat_free a ?_) (db σ)
  intro x hx
  have mem : x ∈ a.vars := Classical.byContradiction (fun h =>
    hx (Form.fresh_of_not_mem_vars h))
  simp [ρ,hk _ mem,Ops.eval]

theorem sound {i : Nat} (h : R.Models i) (hl : Means R L) :
    FragCalc.Induction (admits L i) R.graphs := by
  intro a ha _ hf σ
  obtain ⟨b,hb,_,db⟩ := admitted_matrix h.toBasic hl ha
  have erase (u v : D) :
      R.graphs.sat (set (set σ 1 u) 0 v) a ↔ R.graphs.sat (set σ 0 v) a := by
    apply R.graphs.sat_free
    intro k hk
    have hne : k ≠ 1 := by
      intro he
      subst k
      exact hk (Form.fresh_of_not_mem_vars hf)
    simp only [Semantics.set, if_neg hne]
  simp only [Form.inductionAx, Form.eq, Str.sat, Str.sat_conj, Str.atomic,
    set_self, set_other (by decide : 1 ≠ 0), erase]
  rintro ⟨start, step⟩
  have ind := h.ind b hb 0 σ
  simp only [← db] at ind
  exact ind (start R.zero rfl) (fun d hd =>
    step d (by rintro z rfl; exact hd) (R.succ d) rfl)

end SIT.FragPresentation
