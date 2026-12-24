import Blocks.Prune

/-!
# Number of explicit constructor records and literal bits

The board contains at most a fixed number of records per long line.
References to subformulas of literal leaves cost no extra records.
We allow a list with duplicates throughout.
-/
namespace Blocks.Search
open SIT SIT.Form SIT.Replay SIT.Marking SIT.FragLengthGraph
open SIT.FragPresentation.Guards

variable {a b c : Fm} {p l m : List Fm} {d t : Nat}

def subterms : Fm → List Fm
  | .atom a => [.atom a]
  | .hole i _ => nomatch i
  | .imp a b => .imp a b :: (subterms a ++ subterms b)
  | .iff a b => .iff a b :: (subterms a ++ subterms b)
  | .neg a => .neg a :: subterms a
  | .all i a => .all i a :: subterms a
  | .bd i j a => .bd i j a :: subterms a

def leaves (l : List Fm) := l.flatMap subterms

theorem sub_self (a : Fm) : a ∈ subterms a := by
  cases a with
  | hole i => cases i
  | _ => simp only [subterms,List.mem_cons,true_or]

theorem sub_child (h : a ∈ children b) (e : c ∈ subterms a) : c ∈ subterms b := by
  cases b with
  | atom => simp [children] at h
  | hole i => cases i
  | imp | iff =>
    simp [children] at h
    rcases h with rfl|rfl <;> simp [subterms,e]
  | neg | all | bd =>
    cases List.mem_singleton.mp h
    exact List.mem_cons_of_mem _ e

theorem sub_close (h : a ∈ subterms b) (e : c ∈ children a) : c ∈ subterms b := by
  have s : c ∈ subterms a := sub_child e (sub_self c)
  induction b with
  | atom => cases List.mem_singleton.mp h; exact s
  | hole i => cases i
  | imp u v hu hv | iff u v hu hv =>
    simp only [subterms,List.mem_cons,List.mem_append] at h ⊢
    rcases h with rfl|h|h
    · simpa [subterms] using s
    · exact .inr (.inl (hu h))
    · exact .inr (.inr (hv h))
  | neg u hu | all _ u hu | bd _ _ u hu =>
    simp only [subterms,List.mem_cons] at h ⊢
    rcases h with rfl|h
    · simpa [subterms] using s
    · exact .inr (hu h)

theorem mark_sub (h : a ∈ marks d [b]) : a ∈ subterms b := by
  induction d generalizing a with
  | zero => cases List.mem_singleton.mp h; exact sub_self _
  | succ d ih =>
    rcases List.mem_append.mp h with h|h
    · cases List.mem_singleton.mp h; exact sub_self _
    obtain ⟨x,hx,ha⟩ := List.mem_flatMap.mp h
    exact sub_close (ih hx) ha

theorem sub_length (a : Fm) : (subterms a).length ≤ a.len := by
  induction a with
  | hole i => cases i
  | atom => simp [subterms,Atom.len,len]
  | _ => simp only [subterms,List.length_cons,List.length_append,len]; omega

theorem leaves_length (p : List Fm) : (leaves p).length ≤ cost weight p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons a p ih =>
    change (subterms a ++ leaves p).length ≤ weight a + cost weight p
    rw [List.length_append]
    exact Nat.add_le_add (Nat.le_trans (sub_length a) (Nat.le_add_right _ 1)) ih

theorem children_length (p : List Fm) : (p.flatMap children).length ≤ 2 * p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons a p ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have h : (children a).length ≤ 2 := by
      cases a with
      | hole i => cases i
      | _ => simp [children]
    omega

theorem marks_length (d : Nat) (p : List Fm) :
    (marks d p).length ≤ (2^(d+1)-1)*p.length := by
  induction d with
  | zero => simp [marks]
  | succ d ih =>
    have h := Nat.one_le_two_pow (n := d+1)
    rw [marks,List.length_append]
    have e : 2^(d+1+1)-1 = 1 + 2*(2^(d+1)-1) := by rw [Nat.pow_succ']; omega
    rw [e,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.le_trans (children_length _)
      (Nat.mul_le_mul_left 2 ih)) _

theorem length_cost (h : Short t p) : cost weight p ≤ (t+1)*p.length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.length_cons,Nat.mul_succ,cost,Nat.add_comm (weight _)]
    exact Nat.add_le_add (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
      (Nat.succ_le_succ (h a (by simp)))

theorem literals_length (t : Nat) (p : List Fm) :
    (literals t p).length ≤ 2*(long t p).length :=
  Nat.le_trans (List.length_filter_le _ _) (children_length _)

theorem literals_cost (t : Nat) (p : List Fm) :
    cost weight (literals t p) ≤ (t+1)*(2*(long t p).length) :=
  Nat.le_trans (length_cost (fun _ h => (mem_lit.mp h).2))
    (Nat.mul_le_mul_left _ (literals_length t p))

def reach := layers + (guardHeight lengthF + 8)
def records (t : Nat) (p : List Fm) :=
  (marks reach (long t p)).map (prune (mask t p))
def board (l r : List Fm) := fallback :: (leaves l ++ r)

def recordFactor := 2^(reach+1)-1

theorem records_length (t : Nat) (p : List Fm) :
    (records t p).length ≤ recordFactor * (long t p).length := by
  rw [records,List.length_map]
  exact marks_length _ _

theorem mask_cases (h : a ∈ mask t p) :
    a ∈ marks reach (long t p) ∨ a ∈ inside (literals t p) := by
  rcases List.mem_append.mp h with ha|ha
  · rcases List.mem_append.mp ha with ha|ha
    · exact .inl (marks_mono ha (Nat.le_add_right ..))
    · exact .inr ha
  obtain ⟨u,hu,e⟩ := List.mem_flatMap.mp ha
  rcases List.mem_append.mp hu with hv|hv
  · exact .inl (guarded_depth (chosen hv e))
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp hv
  obtain ⟨k,hk,le⟩ := below (guarded_depth (chosen h e))
  exact .inr (List.mem_flatMap.mpr ⟨g,hg,marks_mono hk (by omega)⟩)

theorem prune_on_board (t : Nat) (p : List Fm) (a : Fm) :
    prune (mask t p) a ∈ board (literals t p) (records t p) := by
  by_cases ha : a ∈ mask t p
  · apply List.mem_cons_of_mem
    rcases mask_cases ha with hm|hm
    · exact List.mem_append_right _ (List.mem_map_of_mem hm)
    rw [lit_fixed hm]
    obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp hm
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,hg,mark_sub h⟩)
  · rw [prune_unmarked ha]
    exact List.mem_cons_self ..

theorem child_pruned (h : b ∈ children (prune m a)) :
    ∃ c ∈ children a, prune m c = b := by
  by_cases ha : a ∈ m
  · cases a with
    | hole i => cases i
    | _ => simp [prune,ha,children] at h ⊢ <;> first | exact h.symm | exact h.imp Eq.symm Eq.symm
  · rw [prune_unmarked ha] at h
    cases h

theorem ready (h : a ∈ records t p) (hc : c ∈ children a) :
    c ∈ board (literals t p) (records t p) := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨v,_,rfl⟩ := child_pruned hc
  exact prune_on_board _ _ _

theorem seen (a : Fm) (p : List Fm) (t : Nat) :
    (trim t p a).len ≤ t ∨ trim t p a ∈ board (literals t p) (records t p) := by
  unfold trim
  split
  · exact .inl (by assumption)
  · exact .inr (prune_on_board _ _ _)

end Blocks.Search

