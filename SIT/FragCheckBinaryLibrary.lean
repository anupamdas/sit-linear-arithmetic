import SIT.FragCheckBinaryRules

/-!
# A finite library of binary certificates with a common cost

The two inputs may be entries in the description table for arbitrary
nonstandard words. All premises are already available at the indicated
proof prefix. The result is the exact line on the printed parent.
-/
namespace SIT.FragPositive.Binary
open FragNode Semantics Form FragModal FragModal.Model FragModal.Replay
open FragName.Templates (prev print_prev)
open FragCheck.Pattern
open FragCalc.Stable (Rate)
noncomputable section

def rules (L : Fm) (k : Nat) : List Transfer :=
  [formImp,formIff,absentPair .imp (by decide),absentPair .iff (by decide),
    wellPair .imp (by decide),wellPair .iff (by decide),matrixImp L k,matrixIff L k] ++
  (List.range (k+1)).flatMap (fun j =>
    [rankImp L j true,rankImp L j false,rankIff L j true,rankIff L j false])

variable {i C D E K : Nat} {W : List Nat} {r : Transfer} {hp : (T i).Positive}

private theorem raise_rate (h : Rate hp C D E (r.assumptions W) (r.output W)) (le : E ≤ K) :
    Rate hp C D K (r.assumptions W) (r.output W) := by
  intro m g c q a f hq hf hc hs facts
  exact (h c hq hf hc hs facts).raise le

theorem common_rate (hi : 1 ≤ i) (hp : (T i).Positive) (rs : List Transfer) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∀ C D, ∃ E, ∀ r ∈ rs, Rate hp C D E (r.assumptions W) (r.output W) := by
  induction rs with
  | nil => exact ⟨[],fun _ _ _ _ _ => ⟨0,by simp⟩⟩
  | cons r rs ih =>
    obtain ⟨u,h⟩ := r.rate hi hp
    obtain ⟨v,g⟩ := ih
    refine ⟨u ++ v,?_⟩
    intro W hw cov C D
    obtain ⟨n,hn⟩ := h W hw (fun j p => cov j (List.mem_append_left _ p)) C D
    obtain ⟨l,hl⟩ := g W hw (fun j p => cov j (List.mem_append_right _ p)) C D
    refine ⟨max n l,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|p
    · exact raise_rate hn (Nat.le_max_left ..)
    · exact raise_rate (hl _ p) (Nat.le_max_right ..)

variable {m : Model (T i)} {g : Syntax m} {q a : m.R.Word}

theorem Transfer.emit (r : Transfer)
    (rate : Rate hp C D E (r.assumptions W) (r.output W))
    (hd : (FragScan.Grammar.slots r.tag).length = 2) (c : Closed hp g)
    (hq : Good hp (g.labels hp) q) (w : Bool → m.R.Word)
    (ok : ∀ j, Printed hp g W (w j))
    (cost : ∀ j, m.M.le (w j).scale (power m.R (FragModal.Replay.weight m a) (C+1)))
    (forms : ∀ j, Available hp (g.labels hp) D q a (line hp isForm.body (w j)))
    (facts : ∀ n ∈ r.needs, Available hp (g.labels hp) D q a
      (line hp n.field.graph.body (w n.side))) :
    Emits hp (g.labels hp) E q a
      (line hp r.result.graph.body (combine hp W r.tag (w false) (w true))) := by
  let f (j : Bool) := Classical.choose (ok j)
  have arg (j) : g.form (f j) ∧ (m.stream hp).clean (f j) ∧
      m.M.le (f j).scale (w j).scale ∧ w j = FragName.Templates.wrap hp W (f j) :=
    Classical.choose_spec (ok j)
  have ep (j) : print hp f (prev W j) = w j :=
    (print_prev _ W f j).trans (arg j).2.2.2.symm
  have h := rate c (f := f) hq (fun j => (arg j).1) (fun j => (arg j).2.1)
    (fun j => m.R.trans (arg j).2.2.1 (cost j))
  rw [r.output_print hp W hd,ep,ep] at h
  apply h
  intro B hb
  simp only [assumptions,List.mem_cons,List.mem_map] at hb
  rcases hb with rfl|rfl|⟨n,hn,rfl⟩
  · rw [readCert,line_print,ep]
    exact forms _
  · rw [readCert,line_print,ep]
    exact forms _
  · rw [Need.slot_print,ep]
    exact facts n hn

theorem slots_two {L : Fm} {k : Nat} (h : r ∈ rules L k) :
    (FragScan.Grammar.slots r.tag).length = 2 := by
  simp only [rules,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_flatMap] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|⟨j,_,rfl|rfl|rfl|rfl⟩ <;> rfl

theorem binary_library (hi : 1 ≤ i) (hp : (T i).Positive) (L : Fm) (k : Nat) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∀ C D, ∃ E, ∀ r ∈ rules L k, Rate hp C D E (r.assumptions W) (r.output W) :=
  common_rate hi hp _

end
end SIT.FragPositive.Binary
