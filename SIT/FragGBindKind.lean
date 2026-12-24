import SIT.FragGBindGuard

/-! # Recognized sorts of all guard subexpressions -/
namespace SIT.FragNode.GBind
open FragScan FragScan.Grammar FragNode.Layout
open FragTable (Model)
variable {m : Model} {ρ : Nat → m.R.Word} {t : Tree} {j : Bool}

theorem Tree.kind (h : t.wf j = true) (hv : ∀ k ∈ t.used, (ρ k).isName) :
    Kind m j (t.eval ρ) := by
  induction t generalizing j with
  | input i =>
    simp [wf] at h
    subst j
    exact hv i (by simp [used])
  | lit i =>
    simp [wf] at h
    subst j
    exact FragWord.Word.var_name m.ind m.R i
  | fixed =>
    simp [wf] at h
    subst j
    exact tallies.form_word _
  | one d a ih =>
    simp only [wf,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,hd⟩,h⟩ := h
    apply (tallies.tag_form_iff d hd).mpr
    split at h
    next k e =>
      rw [e]
      exact Args.single (ih h hv)
    next => contradiction
  | two d a b ih ig =>
    simp only [wf,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,hd⟩,h⟩ := h
    apply (tallies.tag_form_iff d hd).mpr
    split at h
    next k l e =>
      rw [e]
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
      exact Args.pair (ih p (fun k hk => hv k (List.mem_append_left _ hk)))
        (ig q (fun k hk => hv k (List.mem_append_right _ hk)))
    next => contradiction
  | three d a b c ih ig ik =>
    simp only [wf,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,hd⟩,h⟩ := h
    apply (tallies.tag_form_iff d hd).mpr
    split at h
    next k l o e =>
      rw [e]
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨p,q⟩,r⟩ := h
      exact Args.triple (ih p (fun k hk => hv k (List.mem_append_left _ (List.mem_append_left _ hk))))
        (ig q (fun k hk => hv k (List.mem_append_left _ (List.mem_append_right _ hk))))
        (ik r (fun k hk => hv k (List.mem_append_right _ hk)))
    next => contradiction

end SIT.FragNode.GBind

namespace SIT.FragNode.GBind.Tree
open FragScan.Grammar Words
variable {a b c : Tree} {d : Tok} {j : Bool}

theorem wf_one (h : (one d a).wf j = true) :
    j = true ∧ d ∈ formTags ∧ ∃ l, slots d = [l] ∧ a.wf l = true := by
  simp only [wf,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨rfl,hd⟩,h⟩ := h
  split at h
  next k e => exact ⟨rfl,hd,k,e,h⟩
  next => contradiction

theorem wf_two (h : (two d a b).wf j = true) :
    j = true ∧ d ∈ formTags ∧ ∃ l r, slots d = [l,r] ∧ a.wf l = true ∧ b.wf r = true := by
  simp only [wf,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨rfl,hd⟩,h⟩ := h
  split at h
  next l r e => exact ⟨rfl,hd,l,r,e,Bool.and_eq_true_iff.mp h⟩
  next => contradiction

theorem wf_three (h : (three d a b c).wf j = true) :
    j = true ∧ d ∈ formTags ∧ ∃ l r s, slots d = [l,r,s] ∧
      a.wf l = true ∧ b.wf r = true ∧ c.wf s = true := by
  simp only [wf,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨rfl,hd⟩,h⟩ := h
  split at h
  next l r s e =>
    simp only [Bool.and_eq_true] at h
    exact ⟨rfl,hd,l,r,s,e,h.1.1,h.1.2,h.2⟩
  next => contradiction

end SIT.FragNode.GBind.Tree
