import Rank.Tiers

/-!
# What the next field means at a boundary, including the last page
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Blocks.Plain.Channel} {L : Book r c} {i j k x y z d t : m.X}

open Blocks.Plain

theorem Setup.pg (s : Setup r) : Mult r.group r.page := by
  obtain ⟨v,_,p⟩ := s.pages
  exact p.1

theorem Setup.nextGroup (s : Setup r) :
    r.nextGroup c i y ↔
      ((r.m ≤ i+r.group ∨ Mult r.page (i+r.group)) → y = 0) ∧
      (¬ (r.m ≤ i+r.group ∨ Mult r.page (i+r.group)) →
        r.cell (r.groups c) (i+r.group) y) := by
  have eq : (r.m ≤ i+r.group ∨ m.lang.multiple r.p (i+r.group) r.page) ↔
      (r.m ≤ i+r.group ∨ Mult r.page (i+r.group)) := by
    rcases le_or_gt r.m (i+r.group) with l|l
    · exact iff_of_true (.inl l) (.inl l)
    · rw [multiple_iff (l.le.trans s.mroom) s.pp]
  read_terms [Region.nextGroup,eq]

theorem Setup.nextPage :
    r.nextPage c i y ↔ (r.m ≤ i+r.page → y = 0) ∧
      (i+r.page < r.m → r.cell (r.pages c) (i+r.page) y) := by
  read_terms [Region.nextPage]

theorem Ledger.delta_zero {n : m.X} {P : m.X → Prop} (u : Ledger m n P) (i x : m.X) :
    u.Delta i i x ↔ x = 0 :=
  ⟨fun d => d.unique (u.self i),by rintro rfl; exact u.self i⟩

theorem Setup.to_page_edge (s : Setup r) (a : Start r r.group i)
    (l : Floor i r.page k) : i+r.group ≤ k+r.page :=
  a.2.gap (s.pg.trans l.1.next) l.2.2

theorem Setup.nextGroup_iff (s : Setup r) (L : Book r c)
    (a : Start r r.group i) (l : Floor i r.page k)
    (h : Start r r.group (i+r.group) →
      ∀ z, r.cell (r.groups c) (i+r.group) z ↔ Group L (i+r.group) z) :
    r.nextGroup c i y ↔ L.Delta (min (i+r.group) r.m) (min (k+r.page) r.m) y := by
  rw [s.nextGroup]
  have d := s.to_page_edge a l
  rcases le_or_gt r.m (i+r.group) with b|b
  · rw [min_eq_right b,min_eq_right (b.trans d),L.delta_zero]
    simp only [b,true_or,not_true_eq_false,true_implies,false_implies,and_true]
  rw [min_eq_left b.le]
  rcases d.eq_or_lt with g|g
  · have z : Mult r.page (i+r.group) := by rw [g]; exact l.1.next
    rw [← g,min_eq_left b.le,L.delta_zero]
    simp only [z,or_true,not_true_eq_false,true_implies,false_implies,and_true]
  have e : ¬ (r.m ≤ i+r.group ∨ Mult r.page (i+r.group)) := by
    rintro (w|w)
    · exact b w
    · exact g (l.1.gap w ((l.2.1).trans_lt (lt_add_of_pos_right i s.gp)))
  have f : Floor (i+r.group) r.page k := ⟨l.1,l.2.1.trans le_self_add,g⟩
  simp only [e,false_implies,not_false_eq_true,true_implies,true_and]
  exact (h ⟨b,a.2.next⟩ _).trans (group_eq b.le f)

theorem Setup.nextPage_iff (L : Book r c) (a : Start r r.page i)
    (h : Start r r.page (i+r.page) →
      ∀ z, r.cell (r.pages c) (i+r.page) z ↔ PageValue L (i+r.page) z) :
    r.nextPage c i y ↔ L.Delta (min (i+r.page) r.m) r.m y := by
  rw [Setup.nextPage]
  rcases le_or_gt r.m (i+r.page) with b|b
  · rw [min_eq_right b,L.delta_zero]
    simp only [b,not_lt_of_ge b,true_implies,false_implies,and_true]
  · rw [min_eq_left b.le]
    exact ⟨fun e => (h ⟨b,a.2.next⟩ _).mp (e.2 b),fun e =>
      ⟨fun n => (b n).elim,fun _ => (h ⟨b,a.2.next⟩ _).mpr e⟩⟩


end
end Rank.Engine

