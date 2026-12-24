import Rank.Accumulate

/-!
# Semantics of group and page fields
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Blocks.Plain.Channel} {L : Book r c} {i j k x y z d t : m.X}

open Blocks.Plain

def Start (r : m.Page) (d i : m.X) := i < r.m ∧ Mult d i

def Near (r : m.Page) (d b : m.X) :=
  ∃ i, Start r d i ∧ r.place i ≤ b ∧ b < r.place i+r.width

theorem place (r : m.Page) (i : m.X) : r.place i = r.base+8*i := by
  read_terms [Region.place]

theorem Setup.cell_iff (s : Setup r) : r.cell t i x ↔
    x ≤ r.m ∧ Slice t (r.place i) r.width x := by
  read_terms [Region.cell,read_iff s.width_bound]

theorem Setup.cell_unique (s : Setup r) (a : r.cell t i x) (b : r.cell t i y) : x = y :=
  (s.cell_iff.mp a).2.unique (s.cell_iff.mp b).2
theorem Setup.cell_bound (s : Setup r) (a : r.cell t i x) : x ≤ r.m :=
  (s.cell_iff.mp a).1
theorem Setup.place_bound (s : Setup r) (l : i ≤ r.m) :
    r.place i+r.width ≤ r.base+16*r.m := by
  rw [place]
  counting [s.length_field]

theorem Setup.near (s : Setup r) (h : 0 < d) (y : m.X) :
    m.lang.inside r.p r.m (fun i =>
      m.lang.allOf [m.lang.multiple r.p i d,m.lang.le (r.place i) y,
        m.lang.lt y (m.lang.add (r.place i) r.width)]) ↔ Near r d y := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,inside s.mroom,Near,Start]
  exact ⟨fun ⟨i,l,p,g⟩ => ⟨i,⟨l,(multiple_iff (l.le.trans s.mroom) h).mp p⟩,g⟩,
    fun ⟨i,⟨l,p⟩,g⟩ => ⟨i,l,(multiple_iff (l.le.trans s.mroom) h).mpr p,g⟩⟩

theorem Setup.level (s : Setup r) (h : 0 < d) (test : m.X → Prop) :
    r.levelOK t d test ↔ (∀ i, Start r d i → test i) ∧
      (∀ b, r.base ≤ b → b < r.stop → Sharp.Bit m.R t b → Near r d b) := by
  unfold Region.levelOK
  rw [bothL,before s.mroom]
  simp only [s.near h]
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.cleanTape,everyL]
  constructor
  · rintro ⟨q,b⟩
    exact ⟨fun i l => (q i l.1 ((multiple_iff (l.1.le.trans s.mroom) h).mpr l.2)).2,
      fun _ u v g => b _ (bit_limit g).le ⟨u,v,g⟩⟩
  · rintro ⟨q,b⟩
    exact ⟨fun i l p => ⟨s.place_bound l.le,q i ⟨l,(multiple_iff (l.le.trans s.mroom) h).mp p⟩⟩,
      fun _ _ a => b _ a.1 a.2.1 a.2.2⟩

theorem Setup.start_scan (s : Setup r) (h : 0 < d) {A : Type} [Variables m A]
    {f : A → m.X} (l : m.Local f) : m.Scan (fun x => Start r d (f x)) := by
  have e (i : m.X) : Start r d i ↔ i < r.m ∧ m.lang.multiple r.p i d :=
    and_congr_right (fun g => (multiple_iff (g.le.trans s.mroom) h).symm)
  have a := l.lift (B := m.X)
  read_all [e,Language.multiple]
  scanning

theorem Local.cell (r : m.Page) (t : m.X) {A : Type} [Variables m A]
    {f g : A → m.X} (i : m.Local f) (x : m.Local g) :
    m.Scan (fun a => r.cell t (f a) (g a)) := by
  read_terms [Region.cell,place]
  apply Scan.and (by scanning)
  apply Local.read <;> scanning


end
end Rank.Engine

