import SIT.FragCheckNeg

/-! # Negation templates on a printed unary description -/
namespace SIT.FragPositive.Negation
open Semantics Form FragNode FragModal FragModal.Model FragModal.Replay
open FragName.Templates (print_wrap prev print_prev)
open FragCheck.Pattern FragCheck.Pattern.Printed
open Binary (Field Need Printed readCert)
open FragCalc.Stable (Rate)
noncomputable section

def rules (L : Fm) (k : Nat) : List Transfer :=
  [form,well,absent,matrix L k] ++
    (List.range (k+1)).flatMap (fun j => [rank L j true,rank L j false])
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


variable {m : Model (T i)} {g : Syntax m} {q a w : m.R.Word}
local infixr:70 " ⋄ " => FragWord.Word.cat (m.weak hp)

def combine (W : List Nat) (x : m.R.Word) :=
  m.R.word ((layout W).header .neg) ⋄ m.R.word ((layout W).pre .neg 0) ⋄ x

theorem print_body (f : Bool → m.R.Word) :
    print hp f (wrapped W) = combine (hp := hp) W (print hp f (prev W false)) := by
  rw [wrapped,print_wrap hp]
  have av : m.R.word [.all,.v,.imp] =
      m.R.word [.all] ⋄ m.R.word (Words.varWord 0) ⋄ m.R.word [.imp] :=
    (FragWord.word_append m.R (m.weak hp) [.all] [.v,.imp]).trans
      (congrArg (FragWord.Word.cat (m.weak hp) (m.R.word [.all]))
        (FragWord.word_append m.R (m.weak hp) [.v] [.imp]))
  have na : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
    FragWord.word_append m.R (m.weak hp) [.neg] [.all]
  have ni : m.R.word [.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.imp] :=
    FragWord.word_append m.R (m.weak hp) [.neg] [.imp]
  have hl : pass W 0 false 2 = all 0 (imp (Form.eq 0 2) (prev W false)) := rfl
  have hd : (layout W).header .neg = FragName.Templates.headers W ++ binder 2 ++
      ([.neg,.imp] ++ Words.word (ctor1 .neg).body ++ [.neg]) := rfl
  have h₀ : (layout W).pre .neg 0 = [.all,.v,.imp] ++ Words.word (Form.eq 0 2) := rfl
  simp only [raw,ex,conj,subst,subst_embed,hl,combine,hd,h₀,binder,
    literal_append hp.hasWords,na,ni,av,FragWord.Word.cat_assoc,print,print_embed,Form.eq,Words.word,
    FragName.Templates.wrap]

theorem Transfer.emit (r : Transfer)
    (rate : Rate hp C D E (r.assumptions W) (r.output W)) (c : Closed hp g)
    (hq : Good hp (g.labels hp) q) (ok : Printed hp g W w)
    (cost : m.M.le w.scale (power m.R (FragModal.Replay.weight m a) (C+1)))
    (forms : Available hp (g.labels hp) D q a (line hp isForm.body w))
    (facts : ∀ n ∈ r.needs, Available hp (g.labels hp) D q a
      (line hp n.graph.body w)) :
    Emits hp (g.labels hp) E q a
      (line hp r.result.graph.body (combine (hp := hp) W w)) := by
  obtain ⟨b,hf,hc,le,rfl⟩ := ok
  let f : Bool → m.R.Word := fun _ => b
  have ep (j) : print hp f (prev W j) = FragName.Templates.wrap hp W b :=
    print_prev _ W f j
  have h := rate c (f := f) hq (fun _ => hf) (fun _ => hc) (fun _ => m.R.trans le cost)
  rw [output,FragName.Templates.arg,line_print,print_body,ep] at h
  apply h
  intro B hb
  simp only [assumptions,List.mem_cons,List.mem_map] at hb
  rcases hb with rfl|⟨n,hn,rfl⟩
  · rw [readCert,line_print,ep]
    exact forms
  · rw [Need.slot_print,ep]
    exact facts n hn

end
end SIT.FragPositive.Negation
