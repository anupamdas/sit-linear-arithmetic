import SIT.SharpPaths

/-! # Fixed bounds on all paths through an MSP guard, including nonstandard names -/
namespace SIT.Sharp.Mark
open Grammar Words Marking MatrixScan
open Syntax (Guard)
noncomputable section
variable {m : World} {L : Fm} {x y z a b c g : m.R.Word} {i : Bool} {k : Nat} {d : Tok}

theorem front (h : child i (m.R.word [d] ⋄ a) b) :
    d ∈ tags ∧ body i a b d := by
  obtain ⟨_,v,e,f,hf,rfl,hb⟩ := h
  obtain ⟨he,rfl⟩ := FragWord.Word.same_cut m.ind e rfl
  cases (List.cons.inj (m.R.word_inj he)).1
  exact ⟨hf,hb⟩

def Covered (k : Nat) (a : m.R.Word) :=
  tallies.form m a ∧ ∀ {s b}, pick s a b → s.length ≤ k

theorem Covered.atom (f : tallies.form m (m.R.word [d] ⋄ a))
    (nd : d ∉ tags) : Covered k (m.R.word [d] ⋄ a) := by
  refine ⟨f,?_⟩
  intro s b h
  cases s with
  | nil => exact Nat.zero_le _
  | cons i s =>
    obtain ⟨_,hc,_⟩ := h
    exact False.elim (nd (front hc).1)

theorem Covered.branch (f : tallies.form m a)
    (step : ∀ {i b}, child i a b → Covered k b) : Covered (k+1) a := by
  refine ⟨f,?_⟩
  intro s b h
  cases s with
  | nil => exact Nat.zero_le _
  | cons i s =>
    obtain ⟨_,hc,hb⟩ := h
    exact Nat.succ_le_succ ((step hc).2 hb)

theorem Covered.unary (f : tallies.form m (m.R.word [d] ⋄ a))
    (hd : d = .neg ∨ d = .all ∨ d = .bd)
    (h : child false (m.R.word [d] ⋄ a) b) (hb : Covered k b) :
    Covered (k+1) (m.R.word [d] ⋄ a) := by
  apply Covered.branch f
  intro i c hc
  have ei : i = false := by
    have t := (front hc).2
    rcases hd with rfl|rfl|rfl <;> exact t.1
  subst i
  exact child_unique h hc ▸ hb

theorem Covered.binary (f : tallies.form m a)
    (both : ∀ i, child i a (if i then b else c))
    (hb : Covered k b) (hc : Covered k c) : Covered (k+1) a := by
  apply Covered.branch f
  intro i u hu
  have e := child_unique hu (both i)
  rw [e]
  cases i
  · exact hc
  · exact hb


theorem Covered.increase {j : Nat} (h : Covered k a) (le : k ≤ j) :
    Covered j a := ⟨h.1,fun g => Nat.le_trans (h.2 g) le⟩

theorem Covered.neg (ha : Covered k a) : Covered (k+1) (m.R.word [.neg] ⋄ a) :=
  .unary (tallies.form_neg ha.1) (.inl rfl) (neg_child ha.1) ha

theorem Covered.imp (ha : Covered k a) (hb : Covered k b) :
    Covered (k+1) (m.R.word [.imp] ⋄ a ⋄ b) :=
  .binary (tallies.form_imp ha.1 hb.1) (imp_child ha.1 hb.1) hb ha

theorem Covered.iff (ha : Covered k a) (hb : Covered k b) :
    Covered (k+1) (m.R.word [.iff] ⋄ a ⋄ b) :=
  .binary (tallies.form_iff_tag ha.1 hb.1) (iff_child ha.1 hb.1) hb ha

theorem Covered.all (hx : x.isName) (ha : Covered k a) :
    Covered (k+1) (m.R.word [.all] ⋄ x ⋄ a) :=
  .unary (tallies.form_all hx ha.1) (.inr (.inl rfl)) (all_child hx ha.1) ha

theorem Covered.bd (hx : x.isName) (hy : y.isName) (ha : Covered k a) :
    Covered (k+1) (m.R.word [.bd] ⋄ (x ⋄ y) ⋄ a) := by
  rw [assoc]
  exact .unary (tallies.form_bd hx hy ha.1) (.inr (.inr rfl)) (bd_child hx hy ha.1) ha

theorem Covered.eq (hx : x.isName) (hy : y.isName) :
    Covered k (m.R.word [.eq] ⋄ x ⋄ y) := 
  .atom (tallies.form_eq hx hy) (by decide)

theorem Covered.zero (hx : x.isName) :
    Covered k (m.R.word [.zero] ⋄ x) := 
  .atom (tallies.form_zero hx) (by decide)

theorem Covered.succ (hx : x.isName) (hy : y.isName) :
    Covered k (m.R.word [.succ] ⋄ x ⋄ y) := 
  .atom (tallies.form_succ hx hy) (by decide)

theorem Covered.le (hx : x.isName) (hy : y.isName) :
    Covered k (m.R.word [.le] ⋄ x ⋄ y) := 
  .atom (tallies.form_le hx hy) (by decide)

theorem Covered.add (hx : x.isName) (hy : y.isName) (hz : z.isName) :
    Covered k (m.R.word [.add] ⋄ (x ⋄ y) ⋄ z) := by
  rw [assoc]
  exact .atom (tallies.form_add hx hy hz) (by decide)

theorem Covered.mul (hx : x.isName) (hy : y.isName) (hz : z.isName) :
    Covered k (m.R.word [.mul] ⋄ (x ⋄ y) ⋄ z) := by
  rw [assoc]
  exact .atom (tallies.form_mul hx hy hz) (by decide)

theorem Covered.fixed (A : Fm) {n : Nat} (hn : height A ≤ n) :
    Covered n (m.R.word (word A)) := by
  have h := FragWord.Word.var_name m.ind m.R
  induction A generalizing n with
  | atom r => 
    cases r <;> rw [word,atomWord,cons_eq] <;> try simp only [append_eq]
    · exact .eq (h _) (h _)
    · exact .zero (h _)
    · exact .succ (h _) (h _)
    · exact .add (h _) (h _) (h _)
    · exact .mul (h _) (h _) (h _)
    · exact .le (h _) (h _)
  | hole i => cases i
  | neg a ih =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      rw [word,cons_eq]
      exact .neg (ih (Nat.le_of_succ_le_succ hn))
  | imp a b ih jh | iff a b ih jh =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      simp only [height,Nat.succ_le_succ_iff,Nat.max_le] at hn
      rw [word,cons_eq,append_eq]
      first | exact .imp (ih hn.1) (jh hn.2) | exact .iff (ih hn.1) (jh hn.2)
  | all x a ih =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      rw [word,cons_eq,append_eq]
      exact .all (h x) (ih (Nat.le_of_succ_le_succ hn))
  | bd x y a ih =>
    cases n with
    | zero => simp [height] at hn
    | succ n =>
      rw [word,cons_eq,append_eq,append_eq]
      exact .bd (h x) (h y) (ih (Nat.le_of_succ_le_succ hn))

theorem guard_frame (hg : Guard L x g) : Covered (guardHeight L + 6) g := by
  have hl : Covered (height L) (m.R.word (Words.word L)) :=
    Covered.fixed L (Nat.le_refl _)
  have h2 := FragWord.Word.var_name m.ind m.R 2
  have h3 := FragWord.Word.var_name m.ind m.R 3
  have h4 := FragWord.Word.var_name m.ind m.R 4
  have sized (a b : m.R.Word) (ha : a.isName) (hb : b.isName) :
      Covered (height L + 4)
        (m.R.word [.all] ⋄ m.R.word (varWord 2) ⋄ m.R.word [.imp] ⋄
          (m.R.word [.eq] ⋄ m.R.word (varWord 2) ⋄ a) ⋄
          m.R.word [.all] ⋄ m.R.word (varWord 3) ⋄ m.R.word [.imp] ⋄
          (m.R.word [.eq] ⋄ m.R.word (varWord 3) ⋄ b) ⋄ m.R.word (word L)) :=
    Covered.all h2 (.imp (.eq h2 ha) (.all h3 (.imp (.eq h3 hb) hl)))
  obtain ⟨⟨hx,_⟩,h⟩ := hg
  rcases h with h|⟨a,_,⟨⟨ha,_⟩,_⟩,h⟩
  · unfold Syntax.GuardTests.matchesE at h
    subst g
    exact Covered.zero hx
  rcases h with h|⟨b,_,⟨⟨hb,_⟩,_⟩,h⟩
  · rcases h with h|h|h|h|h <;> unfold Syntax.GuardTests.matchesE at h <;> subst g
    · exact Covered.eq ha hx
    · exact Covered.succ ha hx
    · exact Covered.all h4 (.imp (.add hx hx h4) (.imp (.neg (.eq h4 ha)) (.succ h4 ha)))
    · exact Covered.increase (sized a x ha hx) (by unfold guardHeight; omega)
    · exact Covered.all h4 (.imp (.increase (sized a _ ha h4) (by unfold guardHeight; omega)) (.le hx h4))
  · rcases h with h|h|h <;> unfold Syntax.GuardTests.matchesE at h <;> subst g
    · exact Covered.add ha hb hx
    · exact Covered.mul ha hb hx
    · have core : Covered (guardHeight L) (m.R.word (Words.word (FragPresentation.MSP.matrix L))) :=
        Covered.fixed _ (FragPresentation.MSP.height L)
      exact Covered.all h3 (.imp (.eq h3 hb) (.all h2 (.imp (.eq h2 ha)
        (.all h4 (.imp (.eq h4 hx) core)))))

end
end SIT.Sharp.Mark
