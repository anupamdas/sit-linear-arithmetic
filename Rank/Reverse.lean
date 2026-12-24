import Rank.Delta

/-!
# Reversed prefix values as actual counts of printed subwords
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Channel} {i j k x y z d u v : m.X}

open Blocks.Plain

def Rev (L : Book r c) (i j x : m.X) :=
  ∃ u, u ≤ r.h ∧ r.fill i u ∧
    ∃ k, k ≤ r.h ∧ k+min j u = u ∧ L.Delta (i+k) (i+u) x

variable {L : Book r c}

theorem Rev.read (a : Rev L i j x) (h : r.fill i u)
    (l : k+min j u = u) : L.Delta (i+k) (i+u) x := by
  obtain ⟨v,_,g,t,_,d,e⟩ := a
  have eq := fill_unique g h
  subst v
  rw [← add_right_cancel (d.trans l.symm)]
  exact e

theorem Rev.unique (a : Rev L i j x) (b : Rev L i j y) : x = y := by
  obtain ⟨_,_,h,_,_,l,d⟩ := b
  exact (a.read h l).unique d

theorem Rev.total (L : Book r c) (l : i ≤ r.m) (j : m.X) : ∃ x, Rev L i j x := by
  obtain ⟨u,b,e,h⟩ := fill_exists r l
  obtain ⟨k,d⟩ := Engine.diff (min_le_right j u)
  rw [add_comm] at d
  have z : k ≤ u := le_self_add.trans d.le
  obtain ⟨x,a,_⟩ := L.diff (add_le_add_left z i) e
  exact ⟨x,u,b,h,k,z.trans b,d,a⟩

theorem Rev.bound (a : Rev L i j x) : x ≤ j ∧ x ≤ r.h := by
  obtain ⟨u,b,h,k,_,l,e⟩ := a
  have z : k ≤ u := le_self_add.trans l.le
  have f := e.le (add_le_add_left z i) (filled h).2
  have y : x ≤ min j u := by counting
  exact ⟨y.trans (min_le_left ..),le_trans (le_trans y (min_le_right ..)) b⟩

theorem Rev.init (L : Book r c) (l : i ≤ r.m) : Rev L i 0 0 := by
  obtain ⟨u,b,_,h⟩ := fill_exists r l
  exact ⟨u,b,h,u,b,by rw [min_eq_left (nn _),add_zero],L.self _⟩

theorem Rev.scan (s : Setup r) (L : Book r c) {A : Type} [Variables m A]
    {a b z : A → m.X} (ha : m.Local a) (hb : m.Local b) (hz : m.Local z) :
    m.Scan fun t => Rev L (a t) (b t) (z t) := by
  have e (x y k : m.X) : k+min x y = y ↔ (x ≤ y ∧ k+x=y) ∨ (y ≤ x ∧ k=0) := by
    rcases le_total x y with l|l
    · rw [min_eq_left l]
      exact ⟨fun h => Or.inl ⟨l,h⟩,by rintro (⟨_,h⟩|⟨t,rfl⟩); exact h; counting⟩
    · rw [min_eq_right l]
      exact ⟨fun h => Or.inr ⟨l,by counting⟩,
        by rintro (⟨t,h⟩|⟨_,rfl⟩); counting; rw [zero_add]⟩
  have a' := ha.lift (B := m.X)
  have a'' := a'.lift (B := m.X)
  have b' := (hb.lift (B := m.X)).lift (B := m.X)
  have z' := (hz.lift (B := m.X)).lift (B := m.X)
  read_terms [Rev,e,Region.fill,Language.shorter]
  apply s.small_h.ex
  apply Scan.and (by scanning)
  apply s.small_h.ex
  apply Scan.and (by scanning)
  apply L.delta <;> scanning

theorem Rev.succ (s : Setup r) (f : r.recent i j d)
    (a : Rev L i j x) (b : Rev L i (j+1) y) :
    m.lang.increment c d x y := by
  obtain ⟨u,_,h,_,_⟩ := (show Rev L i j x from a)
  rcases (s.recent_iff h).mp f with ⟨_,⟨l,rfl⟩|⟨k,l,z,g⟩⟩
  · have e := a.read h (k := 0) (by rw [min_eq_right l,zero_add])
    have t := b.read h (k := 0) (by rw [min_eq_right (l.trans le_self_add),zero_add])
    exact (increment_iff ..).mpr ⟨fun w => (never_tick m c w).elim,fun _ => t.unique e⟩
  have n : j+1 ≤ u := by counting [nn k]
  have e := a.read h (k := k+1) (by rw [min_eq_left (le_self_add.trans n)]; counting)
  have t := b.read h (k := k) (by rw [min_eq_left n]; counting)
  rw [← add_assoc] at e
  obtain ⟨v,dl,_⟩ := L.diff (show i+k ≤ i+k+1 from le_self_add)
    (show i+k+1 ≤ r.m by counting [(filled h).2])
  have ic := (increment_iff ..).mp (increment_at L (by counting [(filled h).2])
    g (recent_limit f) dl)
  have eq := t.unique (dl.join e)
  exact (increment_iff ..).mpr ⟨fun l => by rw [eq,ic.1 l]; ring,
    fun l => by rw [eq,ic.2 l,zero_add]⟩


end
end Rank.Engine

