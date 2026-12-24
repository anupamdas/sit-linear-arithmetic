import Rank.Next

/-!
# Reverse induction on positions of a supplied tape
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Blocks.Plain.Channel} {L : Book r c} {i j k x y z d t : m.X} {T : m.X → m.X → Prop}

open Blocks.Plain

def Correct (r : m.Page) (t : m.X) (T : m.X → m.X → Prop) (i : m.X) :=
  ∀ x, r.cell t i x ↔ T i x

def Ready (r : m.Page) (t d : m.X) (T : m.X → m.X → Prop) :=
  ∀ i, Start r d i → Correct r t T i

theorem Submission.ready (f : Submission r d T t) (s : Setup r)
    (h : ∀ i, Start r d i → ∃ x, T i x) : Ready r t d T := by
  intro i a x
  obtain ⟨v,g⟩ := h i a
  refine ⟨fun p => ?_,f.1 i a x⟩
  have l := s.cell_unique p (f.1 i a v g)
  rw [l]
  exact g

theorem Submission.level (f : Submission r d T t) (s : Setup r) (l : 0 < d)
    {P : m.X → Prop} (h : ∀ i, Start r d i → P i) : r.levelOK t d P :=
  (s.level l _).mpr ⟨h,fun _ _ _ => f.2 _⟩

theorem Plan.decode (p : Plan r d T) (s : Setup r) (d' : 0 < d)
    (h : ∀ i, Start r d i →
      (Start r d (i+d) → Correct r t T (i+d)) → Correct r t T i) : Ready r t d T := by
  let F (j : m.X) := ∀ i, i ≤ r.m → j ≤ i → Start r d i →
    ∀ x, x ≤ r.m → (r.cell t i x ↔ T i x)
  have sf : m.Scan F := by
    unfold F
    apply s.small.all
    apply Scan.imp (by scanning)
    apply Scan.imp
    · apply s.start_scan d'; scanning
    apply s.small.all
    apply Scan.iff
    · apply Local.cell <;> scanning
    · apply p.sharp.pair <;> scanning
  have abr {i j} (a : Start r d i) (l : j ≤ i) (v : F j) : Correct r t T i := by
    intro x
    exact ⟨fun g => (v _ a.1.le l a _ (s.cell_bound g)).mp g,
      fun g => (v _ a.1.le l a _ (p.value _ _ a g)).mpr g⟩
  suffices F 0 from fun _ a => abr a (nn _) this
  refine sf.down s.small (nn _) (fun _ _ j a => (a.1 j).elim) ?_
  intro k _ _ g i _ l a x _
  exact h i a (fun w => abr w (by counting) g) x

theorem Setup.group_exists (s : Setup r) (L : Book r c) (a : i < r.m) :
    ∃ x, Group L i x := by
  obtain ⟨k,l⟩ := floor_exists (s.small.mono a.le) s.pp
  obtain ⟨x,w,_⟩ := L.diff (le_min l.2.2.le a.le) (min_le_right ..)
  exact ⟨x,(group_eq a.le l).mpr w⟩

theorem page_exists (L : Book r c) (a : i < r.m) :
    ∃ x, PageValue L i x := by
  obtain ⟨x,h,_⟩ := L.diff a.le le_rfl
  exact ⟨x,h⟩

theorem Setup.groupOK (s : Setup r) :
    r.groupOK c i ↔ ∃ j, j ≤ r.m ∧ ∃ x, x ≤ r.m ∧ ∃ y, y ≤ r.m ∧
      min (i+r.group) r.m = j ∧ r.groupPrefix c i j x ∧
      r.nextGroup c i y ∧ r.cell (r.groups c) i (x+y) := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.groupOK,up s.mroom,shorter_iff]

theorem Setup.pageOK (s : Setup r) :
    r.pageOK c i ↔ ∃ x, x ≤ r.m ∧ ∃ y, y ≤ r.m ∧
      r.cell (r.groups c) i x ∧ r.nextPage c i y ∧ r.cell (r.pages c) i (x+y) := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.pageOK,up s.mroom]


end
end Rank.Engine

