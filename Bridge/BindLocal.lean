import Bridge.BindRowBase

/-! # Reading every guarded-constructor equation from the literal table -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open Grammar Words FragLengthGraph Build FragDef
open Recast.Names (wrappedWord)
noncomputable section
variable {m : World} {p a b c B q : m.R.Word} {d : Nat} {W : List Nat}
    {u : Data p d W} {ρ : Nat → m.R.Word} {r t : Tree} {j : Nat}
    {f : P → m.R.Word} {i k : P} {s : Tok}

def ReadyNames (u : Data p d W) (B q : m.R.Word) :=
  ∀ t ρ a, First B t ρ a →
    (∀ j ∈ 0 :: t.used, ∀ v, u.name (ρ j) v → m.stream.member q (Field.active.line v)) ∧
    (∀ j ∈ t.used, j ≠ 0 → ∀ v w, u.name (ρ j) v → u.name (ρ 0) w →
      m.stream.member q (Names.separated v w))

omit [View] in
theorem Tree.root (r : Tree) : r ∈ r.nodes := by
  cases r <;> simp [Tree.nodes]

omit [View] in
theorem Tree.subset (h : r ∈ t.nodes) : ∀ z ∈ r.nodes, z ∈ t.nodes := by
  induction t with
  | input | lit | fixed =>
    obtain rfl := List.mem_singleton.mp h
    exact fun _ hz => hz
  | one f a ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact fun _ hz => hz
    exact fun z hz => List.mem_cons_of_mem _ (ih h z hz)
  | two f a b ih jh =>
    rcases List.mem_cons.mp h with rfl|h
    · exact fun _ hz => hz
    rcases List.mem_append.mp h with h|h
    · exact fun z hz => List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (ih h z hz)))
    · exact fun z hz => List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (jh h z hz)))
  | three f a b c ih jh kh =>
    rcases List.mem_cons.mp h with rfl|h
    · exact fun _ hz => hz
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · exact fun z hz => List.mem_cons_of_mem _ (List.mem_append.mpr
          (Or.inl (List.mem_append.mpr (Or.inl (ih h z hz)))))
      · exact fun z hz => List.mem_cons_of_mem _ (List.mem_append.mpr
          (Or.inl (List.mem_append.mpr (Or.inr (jh h z hz)))))
    · exact fun z hz => List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (kh h z hz)))

omit [View] in
theorem Tree.used_iff : j ∈ t.used ↔ Tree.input j ∈ t.nodes := by
  induction t <;> simp_all [Tree.nodes,Tree.used]

omit [View] in
private theorem slot_eq (d : Tok) : FragScan.Grammar.slots d = slots d := by
  cases d <;> rfl

private theorem last {j : Bool} {x y : m.R.Word} (h : input u.name u.get j x y) :
    parts (layout W) u.name u.get s [j] x (m.R.word ((layout W).pre s 0) ⋄ y) :=
  ⟨x,m.stream.empty,(rightId x).symm,y,m.stream.empty,by rw [rightId]; rfl,h,rfl,rfl⟩

theorem from_binary {l n : Bool}
    (tag : s ∈ formTags) (sh : slots s = [l,n])
    (mark : Mark.marked lengthF p d (m.R.word [s] ⋄ b ⋄ c))
    (first : input u.name u.get l b (atKey W f i))
    (second : input u.name u.get n c (atKey W f k)) :
    u.term (m.R.word [s] ⋄ b ⋄ c) = atNode W f (raw2 s i k) := by
  apply u.marked_eq mark
  refine ⟨s,tag,_,_,rfl,print2 (m:=m.target) hasWords W f s (by rw [slot_eq,sh]; rfl) i k,?_⟩
  rw [sh]
  exact ⟨_,_,rfl,_,_,rfl,first,last second⟩

theorem Values.part (v : Values u t ρ a f) (h : Matches B t ρ a) (ht : t ∈ patterns)
    (mark : Mark.marked lengthF p d B) (hr : r ∈ t.nodes) :
    input u.name u.get r.flag (r.eval ρ) (atKey W f (key r)) := by
  have k := (h.info ht mark hr).2.1
  have b := v.child hr
  change (if r.flag then u.get (r.eval ρ) (atKey W f (key r)) else
    u.name (r.eval ρ) (atKey W f (key r))) at b
  unfold Kind at k
  unfold input
  split <;> rename_i e
  · rw [if_pos e] at b k; exact ⟨k,b⟩
  · rw [if_neg e] at b k; exact ⟨k,b⟩

theorem Values.localFacts (v : Values u t ρ a f) (h : Matches B t ρ a) (ht : t ∈ patterns)
    (mark : Mark.marked lengthF p d B) (first : First B t ρ a) (names : ReadyNames u B q)
    (hr : r ∈ t.nodes) : localFact W f q r := by
  have rd := v.child hr
  obtain ⟨ok,_,seen,_⟩ := h.info ht mark hr
  have ask (z) (hz : z ∈ r.nodes) :=
    v.part h ht mark (Tree.subset hr z hz)
  cases r with
  | input j =>
    exact (names _ _ _ first).1 j
      (List.mem_cons_of_mem _ (Tree.used_iff.mpr hr)) _ rd
  | lit j => exact Recast.Names.Graph.standard u.names j rd
  | fixed A =>
    exact exact_full W u.names (fun _ _ => u.equation) A (seen rfl) _ rd
  | one s x =>
    simp only [Tree.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    have first := ask x (List.mem_cons_of_mem _ x.root)
    refine (u.term_eq (a:=m.R.word [s] ⋄ x.eval ρ) rd).symm.trans ?_
    apply u.marked_eq (Full.head (seen rfl))
    refine ⟨s,ok.1.1,_,_,rfl,
      print1 (m:=m.target) hasWords W f s (by rw [slot_eq,ok.1.2]; rfl) (key x),?_⟩
    rw [ok.1.2]
    exact last first
  | two s x y =>
    simp only [Tree.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    have first := ask x (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl x.root)))
    have second := ask y (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr y.root)))
    exact (u.term_eq (a:=m.R.word [s] ⋄ x.eval ρ ⋄ y.eval ρ) rd).symm.trans
      (from_binary ok.1.1.1 ok.1.1.2 (Full.head (seen rfl)) first second)
  | three s x y z =>
    simp only [Tree.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    have first := ask x (List.mem_cons_of_mem _ (List.mem_append.mpr
      (Or.inl (List.mem_append.mpr (Or.inl x.root)))))
    have second := ask y (List.mem_cons_of_mem _ (List.mem_append.mpr
      (Or.inl (List.mem_append.mpr (Or.inr y.root)))))
    have third := ask z (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr z.root)))
    refine (u.term_eq (a:=m.R.word [s] ⋄ x.eval ρ ⋄ y.eval ρ ⋄ z.eval ρ) rd).symm.trans ?_
    apply u.marked_eq (Full.head (seen rfl))
    refine ⟨s,ok.1.1.1.1,_,_,rfl,
      print3 (m:=m.target) hasWords W f s (by rw [slot_eq,ok.1.1.1.2]; rfl)
        (key x) (key y) (key z),?_⟩
    rw [ok.1.1.1.2]
    exact ⟨_,_,rfl,_,_,rfl,first,_,_,rfl,_,_,rfl,second,last third⟩

end
end SIT.Sharp.Recast.Node.Bind
