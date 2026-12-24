import Blocks.Records

/-!
# Numerical encoding of a search trial

Each constructor has four tag bits and three equal-width fields.
Literal leaves use the ordinary proof word codec. A trial consists of
two bounded integers and two small size parameters.
-/

namespace Blocks.Search
open SIT SIT.Form SIT.Replay SIT.Marking SIT.Words

variable {a b c d w k n s : Nat} {l r p : List Fm} {e : Entry} {es : List Entry}

def push (w a b : Nat) := a + 2^w*b
def left (w c : Nat) := c % (2^w)
def rest (w c : Nat) := c / (2^w)

theorem first (h : a < 2^w) (b : Nat) : left w (push w a b) = a := by
  rw [left,push,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem more (h : a < 2^w) (b : Nat) : rest w (push w a b) = b := by
  rw [rest,push,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt h,Nat.zero_add]

theorem push_lt (ha : a < 2^w) (hb : b < 2^k) :
    push w a b < 2^(w+k) := by
  rw [push,Nat.pow_add]
  exact Nat.lt_of_lt_of_le
    (show a+2^w*b < 2^w*(b+1) by rw [Nat.mul_succ]; omega)
    (Nat.mul_le_mul_left _ hb)

def field (w : Nat) := 4 + (w + (w + w))

def write (w : Nat) (e : Entry) :=
  push 4 e.tag (push w e.x (push w e.y e.z))

def parse (w c : Nat) : Entry :=
  let i := rest 4 c
  let j := rest w i
  ⟨left 4 c,left w i,left w j,rest w j⟩

theorem write_lt (h : Fits w e) : write w e < 2^(field w) :=
  push_lt h.1 (push_lt h.2.1 (push_lt h.2.2.1 h.2.2.2))

theorem parse_write (h : Fits w e) : parse w (write w e) = e := by
  have ht : e.tag < 2^4 := h.1
  simp only [parse,write,first ht,more ht,first h.2.1,more h.2.1,
    first h.2.2.1,more h.2.2.1]

def encode (w : Nat) : List Entry → Nat
  | [] => 0
  | e::es => push (field w) (write w e) (encode w es)

def decode (w : Nat) : Nat → Nat → List Entry
  | 0,_ => []
  | s+1,c => parse w (left (field w) c) :: decode w s (rest (field w) c)

theorem decode_encode (h : ∀ u ∈ es, Fits w u) :
    decode w es.length (encode w es) = es := by
  induction es with
  | nil => rfl
  | cons u es ih =>
    have g := h u (by simp)
    rw [List.length_cons,encode,decode,first (write_lt g),more (write_lt g),parse_write g]
    exact congrArg (u :: ·) (ih fun _ hu => h _ (List.mem_cons_of_mem _ hu))

theorem encode_lt (h : ∀ u ∈ es, Fits w u) :
    encode w es < 2 ^ (field w * es.length) := by
  induction es with
  | nil => simp [encode]
  | cons u es ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,encode]
    exact push_lt (write_lt (h u (by simp))) (ih fun _ hu => h _ (List.mem_cons_of_mem _ hu))

theorem lit_bound (l : List Fm) : proofCode l < 2^(4*cost weight l+1) := by
  have h := bits_up (proofCode l)
  have e : (l.map (fun a => a.len + 1)).sum = cost weight l := by
    clear h
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons,List.sum_cons,cost,weight,ih]
  rwa [bits,proofCode_log2,e] at h

structure Trial where
  width : Nat
  literalsCode : Nat
  count : Nat
  recordsCode : Nat
  deriving DecidableEq

def Trial.Small (u : Trial) (k : Nat) :=
  u.width ≤ k ∧ u.literalsCode < 2^k ∧ u.count ≤ k ∧ u.recordsCode < 2^k

def Trial.lits (u : Trial) := (Decode.decodeProof u.literalsCode).getD []
def Trial.rows (u : Trial) := decode u.width u.count u.recordsCode

def Trial.Shows (u : Trial) (a : Fm) :=
  ∃ i < (fixed u.lits).length + u.count, readAt u.lits u.rows (2^u.width) i = some a

def formTrial (w : Nat) (l r : List Fm) : Trial :=
  ⟨w,proofCode l,r.length,encode w (render l r)⟩

theorem trial_small (h : ∀ u ∈ render l r, Fits w u)
    (hw : w ≤ k) (hl : 4*cost weight l+1 ≤ k) (hr : field w * r.length ≤ k) :
    (formTrial w l r).Small k := by
  have g : r.length ≤ field w * r.length :=
    Nat.le_mul_of_pos_left _ (by unfold field; omega)
  have he := encode_lt h
  rw [render,List.length_map] at he
  exact ⟨hw,Nat.lt_of_lt_of_le (lit_bound l) (Nat.pow_le_pow_right (by decide) hl),
    Nat.le_trans g hr,Nat.lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) hr)⟩

theorem trial_lits (w : Nat) (l r : List Fm) : (formTrial w l r).lits = l := by
  simp [Trial.lits,formTrial,Decode.decodeProof_code]

theorem trial_rows (h : ∀ u ∈ render l r, Fits w u) :
    (formTrial w l r).rows = render l r := by
  have h' := decode_encode h
  rw [render,List.length_map] at h'
  exact h'

theorem trial_shows {a : Fm} (h : ∀ u ∈ render l r, Fits w u) (g : Ready l r)
    (ha : a ∈ board l r) (hn : height a < 2^w) :
    (formTrial w l r).Shows a := by
  have hi := address ha
  obtain ⟨he,_⟩ := List.getElem?_eq_some_iff.mp hi
  rw [board_eq,List.length_append] at he
  rw [Trial.Shows,trial_lits,trial_rows h]
  exact ⟨_,he,read_ok g hi hn⟩

end Blocks.Search

