import Blocks.Cutoff

/-!
# Referencing literal formulas and constructor records

A trial uses a list of literal formulas, followed by constructor records
whose child addresses may be in any order. Read out a bounded number of
rounds in parallel. On a well-founded board the answer at an address
stabilizes no later than the formula's height plus one.
-/
namespace Blocks.Search
open SIT SIT.Form SIT.Replay SIT.Marking

structure Entry where
  tag : Nat
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq

def entry (atNode : Fm → Nat) : Fm → Entry
  | .atom (.eq i j) => ⟨2,i,j,0⟩
  | .atom (.zero i) => ⟨3,i,0,0⟩
  | .atom (.succ i j) => ⟨4,i,j,0⟩
  | .atom (.add i j k) => ⟨5,i,j,k⟩
  | .atom (.mul i j k) => ⟨6,i,j,k⟩
  | .atom (.le i j) => ⟨7,i,j,0⟩
  | .hole i _ => nomatch i
  | .imp a b => ⟨8,atNode a,atNode b,0⟩
  | .neg a => ⟨9,atNode a,0,0⟩
  | .iff a b => ⟨10,atNode a,atNode b,0⟩
  | .all i a => ⟨11,i,atNode a,0⟩
  | .bd i j a => ⟨12,i,j,atNode a⟩

def Entry.build (get : Nat → Option Fm) (r : Entry) : Option Fm :=
  match r.tag with
  | 2 => some (.atom (.eq r.x r.y))
  | 3 => some (.atom (.zero r.x))
  | 4 => some (.atom (.succ r.x r.y))
  | 5 => some (.atom (.add r.x r.y r.z))
  | 6 => some (.atom (.mul r.x r.y r.z))
  | 7 => some (.atom (.le r.x r.y))
  | 8 => do return imp (← get r.x) (← get r.y)
  | 9 => do return neg (← get r.x)
  | 10 => do return iff (← get r.x) (← get r.y)
  | 11 => do return all r.x (← get r.y)
  | 12 => do return bd r.x r.y (← get r.z)
  | _ => none

variable {a b : Fm} {l r p : List Fm} {t i n w : Nat}

theorem build_entry {addr : Fm → Nat} {get : Nat → Option Fm}
    (h : ∀ b ∈ children a, get (addr b) = some b) :
    (entry addr a).build get = some a := by
  cases a with
  | atom c => cases c <;> rfl
  | hole i => cases i
  | imp | iff =>
    simp [children] at h
    simp [entry,Entry.build,h]
  | neg | all | bd =>
    simp [children] at h
    simp [entry,Entry.build,h]

theorem address {l : List Fm} (h : a ∈ l) : l[l.idxOf a]? = some a := by
  induction l with
  | nil => cases h
  | cons u l ih =>
    by_cases e : u = a
    · subst u; simp [List.idxOf_cons]
    · have e' : (u == a) = false := by simpa
      have h' := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      simpa only [List.idxOf_cons,e',Bool.cond_false,List.getElem?_cons_succ]
        using ih h'

def fixed (l : List Fm) := fallback :: leaves l

theorem board_eq (l r : List Fm) : board l r = fixed l ++ r := rfl
def render (l r : List Fm) := r.map (entry (board l r).idxOf)

def readAt (l : List Fm) (e : List Entry) : Nat → Nat → Option Fm
  | 0, i => (fixed l)[i]?
  | f+1, i =>
    if i < (fixed l).length then (fixed l)[i]?
    else (e[i - (fixed l).length]?).bind (Entry.build (readAt l e f))

def Ready (l r : List Fm) := ∀ a ∈ r, ∀ b ∈ children a, b ∈ board l r

theorem generated (t : Nat) (p : List Fm) : Ready (literals t p) (records t p) :=
  fun _ ha _ hb => ready ha hb

theorem read_ok (hr : Ready l r) (h : (board l r)[i]? = some a)
    (hn : height a < n) : readAt l (render l r) n i = some a := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    rw [readAt]
    rw [board_eq] at h
    split
    · rename_i hi
      rwa [List.getElem?_append_left hi] at h
    · rename_i hi
      rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at h
      rw [render,List.getElem?_map,h]
      change (entry (board l r).idxOf a).build (readAt l (render l r) n) = some a
      apply build_entry
      intro b hb
      apply ih (address (hr a (List.mem_of_getElem? h) _ hb))
      have := SIT.FragPresentation.Guards.child_height hb
      omega

theorem height_lt_len (a : Fm) : height a < a.len := by
  induction a with
  | hole i => cases i
  | atom c => simp [height,len,Atom.len]; omega
  | _ => simp only [height,len]; omega

theorem member_weight (h : a ∈ p) : weight a ≤ cost weight p := by
  induction p with
  | nil => cases h
  | cons b p ih =>
    rw [cost]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem mark_len {d : Nat} (h : a ∈ marks d (long t p)) : a.len < cost weight p := by
  induction d generalizing a with
  | zero => exact member_weight (mem_long.mp h).1
  | succ d ih =>
    rcases List.mem_append.mp h with h|h
    · exact member_weight (mem_long.mp h).1
    obtain ⟨b,hb,hc⟩ := List.mem_flatMap.mp h
    exact Nat.lt_trans (shorter hc) (ih hb)

theorem record_len (h : a ∈ records t p) : a.len < 2*cost weight p := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  exact Nat.lt_of_le_of_lt (prune_len _ _) (Nat.mul_lt_mul_of_pos_left
    (mark_len hb) (by decide))

theorem entry_fits {addr : Fm → Nat}
    (ha : a.len < n) (h : ∀ b ∈ children a, addr b < n) :
    let e := entry addr a
    e.tag < 16 ∧ e.x < n ∧ e.y < n ∧ e.z < n := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  cases a with
  | hole i => cases i
  | atom c =>
    cases c <;> simp [entry,len,Atom.len,Atom.vars,varLen] at ha ⊢ <;> omega
  | imp | iff | neg | all | bd =>
    simp [entry,children,len,varLen] at h ha ⊢
    all_goals omega

def Fits (w : Nat) (e : Entry) :=
  e.tag < 16 ∧ e.x < 2^w ∧ e.y < 2^w ∧ e.z < 2^w

theorem rows_fit (hr : Ready l r) (hb : (board l r).length ≤ 2^w)
    (len : ∀ a ∈ r, a.len < 2^w) :
    ∀ e ∈ render l r, Fits w e := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  apply entry_fits (len a ha)
  intro b h
  obtain ⟨hh,_⟩ := List.getElem?_eq_some_iff.mp (address (hr a ha b h))
  exact Nat.lt_of_lt_of_le hh hb

theorem read_generated (hr : a ∈ records t p) (h : 2 * cost weight p ≤ n) :
    let l := literals t p
    let r := records t p
    ∃ i < (board l r).length, readAt l (render l r) n i = some a := by
  have hi := address (a := a) (l := board (literals t p) (records t p))
    (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
  obtain ⟨hl,_⟩ := List.getElem?_eq_some_iff.mp hi
  exact ⟨_,hl,read_ok (generated _ _) hi
    (Nat.lt_of_lt_of_le (Nat.lt_trans (height_lt_len _) (record_len hr)) h)⟩

end Blocks.Search

