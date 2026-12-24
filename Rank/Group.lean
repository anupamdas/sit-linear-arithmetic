import Rank.AtTotal

/-!
# Building the temporary totals by one sharp comprehension
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Blocks.Plain.Channel} {L : Book r c} {a b j y x z : m.X} {t : ℕ → m.X}

open Blocks.Plain

/-- Part of one group starting at a piece boundary. -/
structure Range (r : m.Page) (a b : m.X) : Prop where
  le : a ≤ b
  room : b ≤ r.m
  cap : b ≤ a+r.group
  pos : Mult r.h a

namespace Range

theorem fit (g : Range r a b) (l : a+j*r.h < b) : j*r.h < r.group := by
  have h := l.trans_le g.cap
  exact (add_lt_add_iff_left _).mp h

theorem index (g : Range r a b) (s : Setup r) (l : a+j*r.h < b) : j < r.group :=
  (k_le s.hp j).trans_lt (g.fit l)

theorem piece (g : Range r a b) (s : Setup r) (l : a+j*r.h < b) : r.piece (a+j*r.h) :=
  s.piece_iff.mpr ⟨l.trans_le g.room,g.pos.add ⟨j,rfl⟩⟩

theorem advance (_g : Range r a b) (s : Setup r) (l : a+j*r.h < b) :
    ∃ z, 0 < z ∧ z ≤ r.h ∧ a+j*r.h+z ≤ b ∧
      min (a+j*r.h+r.h) b = a+j*r.h+z := by
  have p := lt_min (lt_add_of_pos_right (a+j*r.h) s.hp) l
  obtain ⟨z,d⟩ := diff p.le
  rw [← d] at p
  have bound := d.le.trans (min_le_left ..)
  exact ⟨z,by counting,(add_le_add_iff_left _).mp bound,d.le.trans (min_le_right ..),d.symm⟩

theorem bound (g : Range r a b) (l : L.Delta a x y) (d : a ≤ x) (u : x ≤ b) :
    y ≤ r.group :=
  (add_le_add_iff_left a).mp ((l.le d (u.trans g.room)).trans (u.trans g.cap))

end Range

def Target (L : Book r c) (a b i y : m.X) :=
  ∃ j, j < r.group ∧ a+j*r.h < b ∧ i = j*m.R.len r.group ∧
    ∃ k, k ≤ r.m ∧ min (a+j*r.h+r.h) b = k ∧ L.Delta a k y

theorem Local.short (A : Type) [Variables m A] {a b d : A → m.X}
    (ha : m.Local a) (hb : m.Local b) (hd : m.Local d) :
    m.Scan (fun x => min (a x) (b x) = d x) := by
  simp only [← shorter_iff]
  read_terms [Language.shorter]
  scanning

theorem Range.tasks (g : Range r a b) (s : Setup r) (L : Book r c) :
    Fields (32*r.ell) r.group (m.R.len r.group) (Target L a b) := by
  constructor
  · unfold Target
    apply s.small_g.ex_lt
    apply Scan.and (by scanning)
    apply Scan.and (by scanning)
    apply s.small.ex
    apply Scan.and
    · apply Local.short <;> scanning
    · apply L.delta <;> scanning
  · rintro _ x ⟨j,_,l,rfl,k,_,rfl,p⟩
    have v := g.bound p (le_min (by counting [nn (j*r.h),nn r.h]) g.le) (min_le_right ..)
    exact ⟨s.chunks_fit (g.fit l),v,lmono v⟩
  · rintro _ x _ y ⟨j,_,_,rfl,k,_,rfl,p⟩ ⟨j',_,_,rfl,k',_,rfl,t⟩
    by_cases e : j = j'
    · subst j'
      exact .inr (.inr ⟨rfl,p.unique t⟩)
    rw [mul_comm j,mul_comm j']
    exact (disjoint_product e).imp_right Or.inl

theorem Range.totals (g : Range r a b) (s : Setup r) (L : Book r c) (u : m.Upper) :
    ∃ t : ℕ → m.X, (∀ j, j < 32 → m.R.len (t j) ≤ r.ell) ∧ (∀ j, t (32+j) = 0) ∧
      ∀ j, a+j*r.h < b → ∀ x, L.Delta a (min (a+j*r.h+r.h) b) x → r.atTotal t j x := by
  obtain ⟨w,_,f,_⟩ := (g.tasks s L).store u ((Setup.small_ell r).scale 32) s.small_g
  obtain ⟨t,h,l,e⟩ := s.cut_chunks w
  refine ⟨t,h,l,fun j d x k => s.total_from e (g.fit d) (f _ x ?_)⟩
  exact ⟨j,g.index s d,d,rfl,_,(min_le_right ..).trans g.room,rfl,k⟩


end
end Rank.Engine

