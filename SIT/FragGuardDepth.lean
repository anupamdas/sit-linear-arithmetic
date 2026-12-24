import SIT.FragGuardFrame

/-!
# Child paths through literal guards

A finite frame with no holes bounds every accepted path of immediate
formula children. This uses the actual parser's child relation and
its uniqueness laws, even for arbitrary internal names.
-/
namespace SIT.FragCheck.GuardMark
open FragBuss FragPresentation FragScan FragScan.Grammar Marking Words
open FragTable (Model)
open Pattern Pattern.Printed
noncomputable section
variable {m : Model} {L : Fm} {x a b c g : m.R.Word} {n : m.D}
    {i : Bool} {k : Nat} {d : Tok}

theorem front (h : tree.child m n i (m.R.word [d] ⋄ a) b) :
    d ∈ FragTable.Grammar.tags ∧ tallies.grammar.body m n i a b d := by
  obtain ⟨_,v,e,f,hf,rfl,hb⟩ := h
  obtain ⟨he,rfl⟩ := FragWord.Word.same_cut m.ind e rfl
  cases (List.cons.inj (m.R.word_inj he)).1
  exact ⟨hf,hb⟩

def Covered (n : m.D) (k : Nat) (a : m.R.Word) :=
  tallies.form m a ∧ ∀ {s b}, tree.reach m n s a b → s.length ≤ k

theorem Covered.atom (f : tallies.form m (m.R.word [d] ⋄ a))
    (nd : d ∉ FragTable.Grammar.tags) : Covered n k (m.R.word [d] ⋄ a) := by
  refine ⟨f,?_⟩
  intro s b h
  cases s with
  | nil => exact Nat.zero_le _
  | cons i s =>
    obtain ⟨_,hc,_⟩ := h
    exact False.elim (nd (front hc).1)

theorem Covered.branch (f : tallies.form m a)
    (step : ∀ {i b}, tree.child m n i a b → Covered n k b) : Covered n (k+1) a := by
  refine ⟨f,?_⟩
  intro s b h
  cases s with
  | nil => exact Nat.zero_le _
  | cons i s =>
    obtain ⟨_,hc,hb⟩ := h
    exact Nat.succ_le_succ ((step hc).2 hb)

theorem Covered.unary (f : tallies.form m (m.R.word [d] ⋄ a))
    (hd : d = .neg ∨ d = .all ∨ d = .bd)
    (h : tree.child m n false (m.R.word [d] ⋄ a) b) (hb : Covered n k b) :
    Covered n (k+1) (m.R.word [d] ⋄ a) := by
  apply Covered.branch f
  intro i c hc
  have ei : i = false := by
    have t := (front hc).2
    rcases hd with rfl|rfl|rfl <;> exact t.1
  subst i
  exact tree.functional h hc ▸ hb

theorem Covered.binary (f : tallies.form m a)
    (both : ∀ i, tree.child m n i a (if i then b else c))
    (hb : Covered n k b) (hc : Covered n k c) : Covered n (k+1) a := by
  apply Covered.branch f
  intro i u hu
  have e := tree.functional hu (both i)
  rw [e]
  cases i
  · exact hc
  · exact hb

theorem frame_covered (n : m.D)
    (hf : Frame (m := m.h.toGraphModel) (FragBuss.positive (Nat.le_refl 1))
      (fun _ => False) id k a b) : Covered n k a := by
  induction hf with
  | hole h => exact h.elim
  | zero hx => exact Covered.atom (tallies.form_zero hx) (by decide)
  | eq hx hy => exact Covered.atom (tallies.form_eq hx hy) (by decide)
  | succ hx hy => exact Covered.atom (tallies.form_succ hx hy) (by decide)
  | le hx hy => exact Covered.atom (tallies.form_le hx hy) (by decide)
  | add hx hy hz =>
    rw [addW,FragWord.Word.cat_assoc]
    exact Covered.atom (tallies.form_add hx hy hz) (by decide)
  | mul hx hy hz =>
    rw [mulW,FragWord.Word.cat_assoc]
    exact Covered.atom (tallies.form_mul hx hy hz) (by decide)
  | neg _ ih =>
    exact Covered.unary (tallies.form_neg ih.1) (Or.inl rfl)
      (FragTable.Grammar.neg_child (F := tallies.grammar) ih.1) ih
  | imp _ _ ih jh =>
    exact Covered.binary (tallies.form_imp ih.1 jh.1)
      (FragTable.Grammar.imp_child (F := tallies.grammar) ih.1 jh.1) jh ih
  | iff _ _ ih jh =>
    exact Covered.binary (tallies.form_iff_tag ih.1 jh.1)
      (FragTable.Grammar.iff_child (F := tallies.grammar) ih.1 jh.1) jh ih
  | all hx _ ih =>
    exact Covered.unary (tallies.form_all hx ih.1) (Or.inr (Or.inl rfl))
      (FragTable.Grammar.all_child (F := tallies.grammar) hx ih.1) ih
  | bd hx hy _ ih =>
    rw [bdW,FragWord.Word.cat_assoc]
    exact Covered.unary (tallies.form_bd hx hy ih.1) (Or.inr (Or.inr rfl))
      (FragTable.Grammar.bd_child (F := tallies.grammar) hx hy ih.1) ih

theorem guard_form (hg : Guard L x g) : tallies.form m g :=
  (frame_covered (a := g) (b := g) m.O.zero (guard_frame hg)).1

theorem depth (hg : Guard L x g) {s b} (h : tree.reach m n s g b) :
    s.length ≤ guardHeight L + 6 :=
  (frame_covered (a := g) (b := g) n (guard_frame hg)).2 h

end
end SIT.FragCheck.GuardMark
