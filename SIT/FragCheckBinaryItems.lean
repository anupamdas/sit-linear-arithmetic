import SIT.FragCheckBinaryLibrary
import SIT.FragNodePrinted
import SIT.FragNodeItems

/-! # Selecting a binary template and discharging its certificate premises -/
namespace SIT.FragPositive.Binary
open FragNode FragNode.Pass FragBuss FragScan FragMatrixScan FragCheck Words FragLengthGraph
open FragScan.Grammar (tallies)
open FragTable (Model)
noncomputable section

variable {m : Model} {q : m.R.Word} {a w : Bool → m.R.Word} {i : Nat} {d : Tok}

structure Ready (i : Nat) (q : m.R.Word) (w : Bool → m.R.Word)
    (d : Tok) (z : Request) (r : Transfer) : Prop where
  mem : r ∈ rules lengthF i
  tag : r.tag = d
  body : r.result.graph.body = test i z
  facts : ∀ n ∈ r.needs, m.stream.member q (line (m := m.h.toGraphModel)
    (positive (Nat.le_refl 1)) n.field.graph.body (w n.side))

theorem sign_request {k : Nat} {b : Bool} : Request.sign k b ∈ requests i ↔ k ≤ i := by
  cases b <;> simp [requests,Nat.lt_succ_iff]

private theorem side_absent (ha : tallies.form m (a false)) (hd : d ≠ .tick)
    (h : Absent (m.R.word [d] ⋄ a false ⋄ a true)) :
    Absent (a false) ∧ Absent (a true) :=
  (Absent.cat_iff ha.endsScan).mp ((Absent.cat_iff (Ends.token hd)).mp h).2

private theorem side_well (ha : tallies.form m (a false)) (hd : d ≠ .bd)
    (h : WellBounds (m.R.word [d] ⋄ a false ⋄ a true)) :
    WellBounds (a false) ∧ WellBounds (a true) :=
  (WellBounds.cat_iff ha.closedScan).mp ((WellBounds.tag hd).mp h)

private theorem well_ready (ha : tallies.form m (a false)) (hd : d ≠ .bd)
    (hr : wellPair d hd ∈ rules lengthF i)
    (f : ∀ j, items i q (a j) (w j) (requests i))
    (h : WellBounds (m.R.word [d] ⋄ a false ⋄ a true)) :
    Ready i q w d .well (wellPair d hd) := by
  obtain ⟨x,y⟩ := side_well ha hd h
  refine ⟨hr,rfl,rfl,?_⟩
  intro n hn
  simp only [wellPair,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl
  · exact f false .well (by simp [requests]) x
  · exact f true .well (by simp [requests]) y

private theorem absent_ready (ha : tallies.form m (a false)) (hd : d ≠ .tick)
    (hr : absentPair d hd ∈ rules lengthF i)
    (f : ∀ j, items i q (a j) (w j) (requests i))
    (h : Absent (m.R.word [d] ⋄ a false ⋄ a true)) :
    Ready i q w d .absent (absentPair d hd) := by
  obtain ⟨x,y⟩ := side_absent ha hd h
  refine ⟨hr,rfl,rfl,?_⟩
  intro n hn
  simp only [absentPair,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl
  · exact f false .absent (by simp [requests]) x
  · exact f true .absent (by simp [requests]) y

private theorem rank_imp (hf : ∀ j, tallies.form m (a j))
    (f : ∀ j, items i q (a j) (w j) (requests i))
    (k : Nat) (b : Bool) (hk : k ≤ i)
    (h : Guarded.holds m lengthF k b (m.R.word [.imp] ⋄ a false ⋄ a true)) :
    Ready i q w .imp (.sign k b) (rankImp lengthF k b) := by
  have xy := (Guarded.imp (tallies.form_imp (hf false) (hf true))
    (hf false) (hf true) lengthF k b).mp h
  refine ⟨List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),by cases b <;> simp⟩),rfl,rfl,?_⟩
  intro n hn
  simp only [rankImp,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl
  · exact f false (.sign k (!b)) (sign_request.mpr hk) xy.1
  · exact f true (.sign k b) (sign_request.mpr hk) xy.2

theorem ready_imp (hf : ∀ j, tallies.form m (a j))
    (f : ∀ j, items i q (a j) (w j) (requests i)) (z : Request) (hz : z ∈ requests i)
    (h : needed i (m.R.word [.imp] ⋄ a false ⋄ a true) z) :
    ∃ r, Ready i q w .imp z r := by
  cases z with
  | form => exact ⟨formImp,by simp [rules],rfl,rfl,by simp [formImp]⟩
  | well => exact ⟨_,well_ready (hf false) (d := .imp) (by decide) (by simp [rules]) f h⟩
  | absent => exact ⟨_,absent_ready (hf false) (d := .imp) (by decide) (by simp [rules]) f h⟩
  | sign k b => exact ⟨_,rank_imp hf f k b (sign_request.mp hz) h⟩
  | matrix =>
    have h₁ := well_ready (hf false) (d := .imp) (by decide) (by simp [rules]) f h.2.1
    have h₂ := absent_ready (hf false) (d := .imp) (by decide) (by simp [rules]) f h.2.2.1
    have h₃ := rank_imp hf f i true (Nat.le_refl i) h.2.2.2
    refine ⟨matrixImp lengthF i,by simp [rules],rfl,rfl,?_⟩
    intro n hn
    rcases List.mem_append.mp hn with hn|hn
    · change n ∈ (wellPair .imp (by decide)).needs ++
        (absentPair .imp (by decide)).needs at hn
      exact (List.mem_append.mp hn).elim (h₁.facts n) (h₂.facts n)
    · exact h₃.facts n hn

private theorem rank_iff (hf : ∀ j, tallies.form m (a j))
    (f : ∀ j, items i q (a j) (w j) (requests i))
    (k : Nat) (b : Bool) (hk : k ≤ i)
    (h : Guarded.holds m lengthF k b (m.R.word [.iff] ⋄ a false ⋄ a true)) :
    Ready i q w .iff (.sign k b) (rankIff lengthF k b) := by
  have xy := (Guarded.iff (tallies.form_iff_tag (hf false) (hf true))
    (hf false) (hf true) lengthF k b).mp h
  refine ⟨List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),by cases b <;> simp⟩),rfl,rfl,?_⟩
  intro n hn
  simp only [rankIff,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl
  · exact f false (.sign k false) (sign_request.mpr hk) xy.1
  · exact f true (.sign k true) (sign_request.mpr hk) xy.2.1
  · exact f true (.sign k false) (sign_request.mpr hk) xy.2.2.1
  · exact f false (.sign k true) (sign_request.mpr hk) xy.2.2.2

theorem ready_iff (hf : ∀ j, tallies.form m (a j))
    (f : ∀ j, items i q (a j) (w j) (requests i)) (z : Request) (hz : z ∈ requests i)
    (h : needed i (m.R.word [.iff] ⋄ a false ⋄ a true) z) :
    ∃ r, Ready i q w .iff z r := by
  cases z with
  | form => exact ⟨formIff,by simp [rules],rfl,rfl,by simp [formIff]⟩
  | well => exact ⟨_,well_ready (hf false) (d := .iff) (by decide) (by simp [rules]) f h⟩
  | absent => exact ⟨_,absent_ready (hf false) (d := .iff) (by decide) (by simp [rules]) f h⟩
  | sign k b => exact ⟨_,rank_iff hf f k b (sign_request.mp hz) h⟩
  | matrix =>
    have h₁ := well_ready (hf false) (d := .iff) (by decide) (by simp [rules]) f h.2.1
    have h₂ := absent_ready (hf false) (d := .iff) (by decide) (by simp [rules]) f h.2.2.1
    have h₃ := rank_iff hf f i true (Nat.le_refl i) h.2.2.2
    refine ⟨matrixIff lengthF i,by simp [rules],rfl,rfl,?_⟩
    intro n hn
    rcases List.mem_append.mp hn with hn|hn
    · change n ∈ (wellPair .iff (by decide)).needs ++
        (absentPair .iff (by decide)).needs at hn
      exact (List.mem_append.mp hn).elim (h₁.facts n) (h₂.facts n)
    · exact h₃.facts n hn

end
end SIT.FragPositive.Binary
