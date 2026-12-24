import Rank.TrimBuilt
import SIT.SharpPrune
import Bridge.AxiomSites

/-!
# Guard-aware marking of an external finite list

The auxiliary word p has the listed spellings as members. It need not
be a derivation. The path bound counts actual positions of the original
roots even when a mark is subsequently used at an identical occurrence.
-/
namespace Rank.Warp.Trim

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {x y z a b c p w : T m} {t n : m.X}
  {xs ys : List (T m)} {f : T m → T m}

open Sharp.Mark Sharp.Grammar
open FragLengthGraph (lengthF)

abbrev Marked (p x : T m) := marked lengthF p 14 x
abbrev Kept (p x : T m) := retained lengthF p 14 x

theorem pack (h : ∀ x ∈ xs, Formed x) :
    ∃ p : T m, (S0 m).breakAt p ∧ ∀ x, has p x ↔ x ∈ xs := by
  induction xs with
  | nil =>
    exact ⟨nil m,.inl rfl,fun x => iff_of_false (no_members m x) (List.not_mem_nil)⟩
  | cons x xs ih =>
    obtain ⟨p,b,e⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨snoc p x,.inr ⟨_,rfl⟩,fun y => ?_⟩
    rw [snoc_iff b (h x (List.mem_cons_self ..)).1.1.clean,e,List.mem_cons,or_comm]

def routes := FragTable.paths (14 + Marking.guardHeight lengthF + 9)
def cap := routes.length

open Classical in
def atPath (x : T m) (i : FragTable.Path) : T m :=
  if h : ∃ y, pick i x y then h.choose else nil m

theorem found {i : FragTable.Path} (e : pick i x y) : atPath x i = y := by
  have g : ∃ z, pick i x z := ⟨_,e⟩
  rw [atPath,dif_pos g]
  exact pick_unique g.choose_spec e

def slotsOf (xs : List (T m)) := xs.flatMap fun x => routes.map (atPath x)

theorem slots_length (xs : List (T m)) : (slotsOf xs).length = cap * xs.length := by
  induction xs with
  | nil => simp [slotsOf]
  | cons x xs ih =>
    unfold slotsOf at *
    rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_cons,Nat.mul_succ,
      Nat.add_comm]
    rfl

theorem in_slots (e : ∀ x, has p x ↔ x ∈ xs) (a : Kept p x) : x ∈ slotsOf xs := by
  obtain ⟨i,u,r,y,g,b⟩ := retained_subset a
  exact List.mem_flatMap.mpr ⟨y,(e y).mp ⟨r,g⟩,List.mem_map.mpr ⟨i,u,found b⟩⟩

def pool (t : m.X) (xs : List (T m)) := (slotsOf xs).filter fun x => decide (size x ≤ t)

theorem pool_length (t : m.X) (xs : List (T m)) : (pool t xs).length ≤ cap * xs.length :=
  (List.length_filter_le _ _).trans_eq (slots_length xs)

theorem pool_small (u : x ∈ pool t xs) : size x ≤ t :=
  of_decide_eq_true (List.mem_filter.mp u).2

theorem pool_kept (e : ∀ x, has p x ↔ x ∈ xs) (a : Kept p x) (b : size x ≤ t) :
    x ∈ pool t xs :=
  List.mem_filter.mpr ⟨in_slots e a,decide_eq_true b⟩

theorem marks_finite (e : ∀ x, has p x ↔ x ∈ xs) :
    ∃ F : Finset (T m), ∀ x, Marked p x → x ∈ F := by
  classical
  exact ⟨(slotsOf xs).toFinset,fun x l => List.mem_toFinset.mpr (in_slots e (.inl l))⟩

end
end Rank.Warp.Trim
