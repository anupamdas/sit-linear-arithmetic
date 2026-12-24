import Rank.Parsed

/-!
# Rank equations and completeness of flag tapes
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok}


open FragLengthGraph (lengthF)
open Sharp.Syntax (Guard)

def jump (s : Bool) (k : ℕ) := if s then k-1 else k

theorem jump_le (s : Bool) (k : ℕ) : jump s k ≤ k := by
  unfold jump; split <;> omega

/-- Uniform algebra of admissible induction matrices. The two signs
are the positive and negative polarity at a displayed constructor.
The tape existence condition is internal comprehension, including
at the level-zero boundary. -/
structure Rating {m : Engine} (h : m.Upper) (U : Theory) where
  val : Text h → Bool → ℕ → Prop
  atom : ∀ {x}, Atomic x → ∀ e k, k ≤ U.level → val x e k
  neg : ∀ {x}, Formed x → ∀ e k, k ≤ U.level →
    (val (tag h .neg ⋄ x) e k ↔ val x (!e) k)
  imp : ∀ {x y}, Formed x → Formed y → ∀ e k, k ≤ U.level →
    (val (tag h .imp ⋄ x ⋄ y) e k ↔ val x (!e) k ∧ val y e k)
  equiv : ∀ {x y}, Formed x → Formed y → ∀ e k, k ≤ U.level →
    (val (tag h .iff ⋄ x ⋄ y) e k ↔
      (val x (!e) k ∧ val y e k) ∧ (val y (!e) k ∧ val x e k))
  bind : ∀ {x b : Text h}, x.isName → Formed b → ∀ e k, k ≤ U.level →
    (val (tag h .all ⋄ x ⋄ b) e k ↔
      ∃ g d, b = tag h .imp ⋄ g ⋄ d ∧ Formed g ∧ Guard lengthF x g ∧ Formed d ∧ val d e k)
  bd : ∀ {x y d : Text h}, x.isName → y.isName → Formed d → ∀ e k, k ≤ U.level →
    (val (tag h .bd ⋄ x ⋄ y ⋄ d) e k ↔
      jump e k ≠ 0 ∧ x ≠ y ∧ val d false (jump e k))
  bits : ∀ (w : Text h) e k, k ≤ U.level → ∃ t,
    m.R.len t ≤ size w ∧ ∀ i, i < size w → (Sharp.Bit m.R t i ↔
      ∃ x, Sharp.Slice w i x ∧ Formed x ∧ val x e k)

theorem flags (r : m.Page) (U : Theory) (i : m.X) (F : Bool → ℕ → Prop) :
    r.flags U i F ↔ ∀ e k, k ≤ U.level → (r.flag e k i ↔ F e k) := by
  rw [Region.flags,allL]
  simp only [allL,liff,List.mem_range,Nat.lt_succ_iff]
  exact ⟨fun h e k l => h k l e (by cases e <;> simp),fun h k l e _ => h e k l⟩

theorem flags_congr {F G : Bool → ℕ → Prop}
    (t : ∀ e k, k ≤ U.level → (F e k ↔ G e k)) :
    r.flags U i F ↔ r.flags U i G := by
  rw [flags,flags]
  exact forall_congr' fun e => forall_congr' fun k => forall_congr' fun l =>
    iff_congr Iff.rfl (t e k l)

def Later (R : Rating h U) (r : m.Page) (w : Text h) (s : m.Pos) :=
  ∀ ⦃t : m.Pos⦄ ⦃y : Text h⦄, s.start < t.start → t.stop ≤ s.stop →
    At w t y → Formed y → r.flags U t.start (R.val y)

variable {R : Rating h U}

theorem Later.get (p : Later R r w s)
    (l : s.start < t.start) (b : t.stop ≤ s.stop) (a : At w t y) (f : Formed y)
    (e : Bool) (k : ℕ) (u : k ≤ U.level) :
    r.flag e k t.start ↔ R.val y e k :=
  (flags ..).mp (p l b a f) e k u

theorem Later.tail (p : Later R r w s) (a : At w s (tag h .neg ⋄ x)) (f : Formed x) :
    r.flags U s.start (fun e k => r.flag (!e) k s.tail.start) ↔
      r.flags U s.start (R.val (tag h .neg ⋄ x)) := by
  apply flags_congr
  intro e k l
  rw [R.neg f e k l]
  exact p.get (t := s.tail) (lt_add_one _) le_rfl a.tail f (!e) k l

theorem Later.arrow (p : Later R r w s)
    (a : At w ⟨s.tail.start,i⟩ x) (b : At w ⟨i,s.stop⟩ y)
    (f : Formed x) (g : Formed y) (e : Bool) (k : ℕ) (l : k ≤ U.level) :
    (r.arrowState ⟨s.tail.start,i⟩ ⟨i,s.stop⟩ e k ↔ R.val x (!e) k ∧ R.val y e k) ∧
    (r.arrowState ⟨i,s.stop⟩ ⟨s.tail.start,i⟩ e k ↔ R.val y (!e) k ∧ R.val x e k) := by
  have u := fun d => p.get (lt_add_one _) b.le a f d k l
  have v := fun d => p.get (t := ⟨i,s.stop⟩) ((lt_add_one _).trans_le a.le) le_rfl b g d k l
  simp only [Region.arrowState,bothL,u,v,and_self,iff_self]


end
end Rank.Print

