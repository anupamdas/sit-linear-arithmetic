import Rank.Ledger
import Rank.KeyUnique

/-!
# Counts on arbitrary printed intervals
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Channel} {i j k x y z d u v : m.X}

open Blocks.Plain

namespace Ledger
variable {n : m.X} {P : m.X → Prop} (L : Ledger m n P)

theorem diff (a : i ≤ j) (b : j ≤ n) : ∃ z, L.Delta i j z ∧ i+z ≤ j := by
  let F (k : m.X) := ∃ z, z ≤ n ∧ L.Delta i k z ∧ i+z ≤ k
  have f : m.Scan F := by
    unfold F
    apply L.small.ex
    apply Scan.and
    · apply L.delta <;> scanning
    scanning
  suffices F j by
    obtain ⟨z,_,g,h⟩ := this
    exact ⟨z,g,h⟩
  refine f.up (L.small.mono b) a ⟨0,nn _,by simp [Delta],by simp⟩ ?_
  rintro k _ l ⟨z,_,h,g⟩
  unfold F
  unfold Delta at *
  rcases L.step k (l.trans_le b) with ⟨_,d⟩|⟨_,d⟩
  · exact ⟨z+1,by counting [nn i],by counting,by counting⟩
  · exact ⟨z,by counting [nn i],by counting,by counting⟩

theorem self (i : m.X) : L.Delta i i 0 := add_zero _

variable {L} 

theorem Delta.unique (a : L.Delta i j x) (b : L.Delta i j y) : x = y :=
  add_left_cancel (a.trans b.symm)
theorem Delta.le (a : L.Delta i j x) (h : i ≤ j) (g : j ≤ n) : i+x ≤ j := by
  obtain ⟨y,b,z⟩ := L.diff h g
  exact a.unique b ▸ z
theorem Delta.bound (a : L.Delta i j x) : x ≤ n :=
  (show x ≤ L.f i+x from le_add_self).trans ((show L.f i+x = L.f j from a).le.trans (L.bound j))
theorem Delta.join (a : L.Delta i j x) (b : L.Delta j k y) : L.Delta i k (x+y) := by
  unfold Delta at *
  rw [← add_assoc,a,b]

theorem Delta.take (a : L.Delta i k (x+y)) (b : L.Delta j k y) : L.Delta i j x :=
  add_right_cancel ((add_assoc ..).trans (a.trans b.symm))
theorem Delta.drop (a : L.Delta i k (x+y)) (b : L.Delta i j x) : L.Delta j k y := by
  unfold Delta at *
  rw [← b,add_assoc,a]
theorem Delta.take' (a : L.Delta i k x) (b : L.Delta j k y) (l : z+y = x) :
    L.Delta i j z := (show L.Delta i k (z+y) by rwa [l]).take b

end Ledger

def Hit (r : m.Page) (c : Channel) (i : m.X) :=
  ∃ d, d ≤ 13 ∧ m.lang.nibble r.p (r.b+i) d ∧ m.lang.occurs c d

abbrev Book (r : m.Page) (c : Channel) := Ledger m r.m (Hit r c)

theorem hit_iff (h : m.lang.nibble r.p (r.b+i) d) (b : d ≤ 13) :
    Hit r c i ↔ m.lang.occurs c d := by
  refine ⟨?_,fun p => ⟨d,b,h,p⟩⟩
  rintro ⟨w,_,f,g⟩
  rw [nibble_unique h f]
  exact g

theorem never_tick (m : Engine) (c : Channel) : ¬m.lang.occurs c 0 := by
  cases c <;> read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Language.occurs] <;> norm_num

theorem increment_iff (c : Channel) (d x y : m.X) : m.lang.increment c d x y ↔
    (m.lang.occurs c d → y=x+1) ∧ (¬m.lang.occurs c d → y=x) := by
  read_terms [Language.increment]

theorem inc_unique (h : m.lang.increment c d x y) (f : m.lang.increment c d x z) :
    y = z := by
  rw [increment_iff] at h f
  by_cases l : m.lang.occurs c d
  · exact (h.1 l).trans (f.1 l).symm
  · exact (h.2 l).trans (f.2 l).symm

theorem hit_scan (r : m.Page) (c : Channel) : m.Scan (Hit r c) := by
  have q : Small (13:m.X) := nat_small m 13
  unfold Hit
  apply q.ex
  apply Scan.and
  · simp only [nibble]
    scanning
  · cases c <;> read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Language.occurs] <;> scanning

theorem Setup.book (s : Setup r) (c : Channel) (h : m.Upper) :
    Nonempty (Book r c) := (hit_scan r c).ledger h s.small

theorem increment_at (L : Book r c) (a : i < r.m)
    (h : m.lang.nibble r.p (r.b+i) d) (b : d ≤ 13)
    (g : L.Delta i (i+1) x) : m.lang.increment c d 0 x := by
  have inc := L.step i a
  rw [hit_iff h b] at inc
  unfold Ledger.Delta at g
  rw [increment_iff]
  rcases inc with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨fun _ => by counting,fun n => (n p).elim⟩
  · exact ⟨fun n => (p n).elim,fun _ => by counting⟩


end
end Rank.Engine

