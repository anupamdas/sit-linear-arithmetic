import Bridge.BindMatch

/-! # Guard matches and typed subterms -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open Grammar Words FragLengthGraph Build FragCheck.Pattern
noncomputable section
variable {m : World} {p a b c B q : m.R.Word} {d : Nat} {W : List Nat}
    {u : Data p d W} {ρ σ : Nat → m.R.Word} {r t : Tree} {j : Nat}

omit [View] in
theorem Tree.transport (h : ∀ j ∈ t.used, ρ j = σ j) : t.eval ρ = t.eval σ := by
  induction t with
  | input i => exact h i (List.mem_singleton.mpr rfl)
  | lit | fixed => rfl
  | one _ _ ih => rw [Tree.eval,Tree.eval,ih h]
  | two _ _ _ ih jh =>
    simp only [Tree.used,List.forall_mem_append] at h
    rw [Tree.eval,Tree.eval,ih h.1,jh h.2]
  | three _ _ _ _ ih jh kh =>
    simp only [Tree.used,List.forall_mem_append] at h
    rw [Tree.eval,Tree.eval,ih h.1.1,jh h.1.2,kh h.2]

theorem matches_exists (mat : (Syntax.exam m).matrix B)
    (all : ∃ x a, B = m.R.word [.all] ⋄ x ⋄ a ∧ x.isName ∧ tallies.form m a) :
    ∃ t ∈ patterns, ∃ ρ a, Matches B t ρ a := by
  obtain ⟨x,y,rfl,hx,_⟩ := all
  obtain ⟨g,a,rfl,guard,e⟩ := (Syntax.matrix_all FragU.cleanLength hx).mp mat
  obtain ⟨t,ht,ρ,rfl,v,rfl⟩ := guard_iff.mp guard
  let B := m.R.word [.all] ⋄ ρ 0 ⋄ m.R.word [.imp] ⋄ t.eval ρ ⋄ a
  let σ := fun j => if j ∈ 0 :: t.used then ρ j else B
  have at0 : σ 0 = ρ 0 := if_pos (List.mem_cons_self ..)
  have used (j) (hj : j ∈ t.used) : σ j = ρ j := if_pos (List.mem_cons_of_mem _ hj)
  refine ⟨t,ht,σ,a,⟨?_,fun _ h => if_neg h⟩,⟨at0.symm ▸ v.1,?_⟩,e,?_⟩
  · intro i hi
    rw [show σ i = ρ i from if_pos hi]
    rcases List.mem_cons.mp hi with rfl|h
    · exact ((Occurs.self m.stream _).left _).right _
    exact ((((Tree.occurs (ρ:=ρ) h).left _).right _).right _).right _
  · intro j hj ne
    rw [at0,used j hj]
    exact v.2 j hj ne
  · rw [at0,Tree.transport used]

def Info (p : m.R.Word) (d : Nat) (B : m.R.Word) (ρ : Nat → m.R.Word) (r : Tree) :=
  (r.ok = true) ∧ Kind r.flag (r.eval ρ) ∧ Seen p d r.flag (r.eval ρ) ∧ Inside (r.eval ρ) B

theorem info (ht : t.ok) (h : ∀ j ∈ t.used, (ρ j).isName)
    (s : Seen p d t.flag (t.eval ρ)) (b : Inside (t.eval ρ) B) (hr : r ∈ t.nodes) :
    Info p d B ρ r := by
  induction t with
  | input | lit | fixed =>
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨ht,kind ht h,s,b⟩
  | one f a ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨ht,kind ht h,s,b⟩
    simp only [Tree.ok,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ih ht.2 h (Seen.one ht.1.2 (kind ht.2 h) (s rfl))
      ((Inside.right ..).trans b) hr
  | two f x y ih jh =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨ht,kind ht h,s,b⟩
    simp only [Tree.ok,Bool.and_eq_true,decide_eq_true_eq] at ht
    simp only [Tree.used,List.forall_mem_append] at h
    have k := Seen.two ht.1.1.2 (kind ht.1.2 h.1) (kind ht.2 h.2) (s rfl)
    rcases List.mem_append.mp hr with hr|hr
    · exact ih ht.1.2 h.1 k.1 ((Inside.left ..).trans ((Inside.right ..).trans b)) hr
    · exact jh ht.2 h.2 k.2 ((Inside.right ..).trans ((Inside.right ..).trans b)) hr
  | three f x y z ih jh kh =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨ht,kind ht h,s,b⟩
    simp only [Tree.ok,Bool.and_eq_true,decide_eq_true_eq] at ht
    simp only [Tree.used,List.forall_mem_append] at h
    have k := Seen.three ht.1.1.1.2 (kind ht.1.1.2 h.1.1) (kind ht.1.2 h.1.2)
      (kind ht.2 h.2) (s rfl)
    rcases List.mem_append.mp hr with hr|hr
    · rcases List.mem_append.mp hr with hr|hr
      · exact ih ht.1.1.2 h.1.1 k.1 ((Inside.left ..).trans ((Inside.right ..).trans b)) hr
      · exact jh ht.1.2 h.1.2 k.2.1
          ((Inside.left ..).trans ((Inside.right ..).trans ((Inside.right ..).trans b))) hr
    · exact kh ht.2 h.2 k.2.2
        ((Inside.right ..).trans ((Inside.right ..).trans ((Inside.right ..).trans b))) hr

theorem Matches.info (h : Matches B t ρ a) (ht : t ∈ patterns)
    (mark : Mark.marked lengthF p d B) (hr : r ∈ t.nodes) :
    Info p d B ρ r := by
  have b := h.binder ht
  refine Bind.info (check ht).1 h.2.1.name ?_ ?_ hr
  · rw [h.2.2.2] at mark
    exact fun _ => (Mark.closure mark b.2.2.2.1 b.2.2.2.2).2
  · rw [h.2.2.2]
    exact (Inside.left ..).trans ((Inside.right ..).trans ((Inside.right ..).trans
      (Inside.right ..)))

end
end SIT.Sharp.Recast.Node.Bind
