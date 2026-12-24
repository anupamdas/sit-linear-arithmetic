import Blocks.Balance

/-!
# The terminal list window identifies the export

The leading token in scan order is nil. Interior separators read as
cons. Equal initial seeds of sufficient length force literal equality
with a prescribed export, regardless of the size of the competing one.
-/

namespace Blocks.Rank
open SIT SIT.Form SIT.Words

def body : List Fm → List Digit
  | [] => []
  | a::p => consD :: (digits (word a) ++ body p)

def headEnd (a : Fm) := nilD :: ((digits (word a)).reverse ++ [consD])

theorem view_body (p : List Fm) : view p = body p ++ [nilD] := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [view,body,ih,List.cons_append,List.append_assoc]

theorem body_append (p q : List Fm) : body (p ++ q) = body p ++ body q := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [body,List.cons_append,ih,List.append_assoc]

theorem scan_end (p : List Fm) (a : Fm) :
    scan (p ++ [a]) = headEnd a ++ (body p).reverse := by
  rw [scan,view_body,body_append]
  simp [body,headEnd]

theorem head_length (a : Fm) : (headEnd a).length = a.len+2 := by
  simp [headEnd,dig_len]

theorem no_sep_var (x : Nat) : Tok.sep ∉ varWord x := by
  induction x with
  | zero => simp [varWord]
  | succ x ih => simp [varWord,ih]

theorem no_sep_atom (a : Atom) : Tok.sep ∉ atomWord a := by
  cases a <;> simp [atomWord,no_sep_var]

theorem no_sep (a : Fm) : Tok.sep ∉ word a := by
  induction a with
  | hole i => cases i
  | _ => simp_all [word,no_sep_atom,no_sep_var]

def readExport (p : List Digit) :=
  (p.tail.takeWhile (fun d => d != consD)).reverse

theorem read_head (a : Fm) (v : List Digit) :
    readExport (headEnd a ++ v) = digits (word a) := by
  have h : ∀ d ∈ (digits (word a)).reverse, (d != consD) = true := by
    intro d hd
    rw [List.mem_reverse] at hd
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
    have g : toDigit b ≠ consD :=
      fun e => no_sep a ((digit_injective b Tok.sep e) ▸ hb)
    exact bne_iff_ne.mpr g
  simp only [readExport,headEnd,List.cons_append,List.tail_cons,List.append_assoc,
    List.takeWhile_append_of_pos h,List.singleton_append,List.takeWhile_cons,
    bne_self_eq_false,Bool.false_eq_true,if_false,List.append_nil,List.reverse_reverse]

variable {a b : Fm} {p q : List Fm} {w z : List Digit} {k h : Nat}

theorem ends_agree (hp : List.IsPrefix (headEnd a) w)
    (hq : List.IsPrefix (headEnd b) w) : a = b := by
  obtain ⟨v,hv⟩ := hp
  obtain ⟨u,hu⟩ := hq
  have g := congrArg readExport (hv.trans hu.symm)
  rw [read_head,read_head] at g
  exact word_inj (digits_inj g)

theorem seed_to_export (hk : a.len+2 ≤ k)
    (h : (scan (p ++ [a])).take k = (scan (q ++ [b])).take k) : a = b := by
  apply ends_agree (w := scan (q ++ [b]))
  · have he : (headEnd a).length ≤ k := by rwa [head_length]
    have hp : List.IsPrefix (headEnd a) ((scan (p ++ [a])).take k) := by
      rw [List.prefix_iff_eq_take,List.take_take,Nat.min_eq_left he,scan_end,List.take_left]
    rw [h] at hp
    exact hp.trans (List.take_prefix _ _)
  · exact ⟨_,(scan_end q b).symm⟩

theorem seed_window (hw : k ≤ w.length) (hk : k ≤ h) :
    (window w h 0).take k = w.take k := by
  rw [window,List.drop_zero,List.take_take,Nat.min_eq_left hk,
    List.take_append_of_le_length hw]

theorem window_export (hk : a.len+2 ≤ k) (hh : k ≤ h)
    (hs : k ≤ (scan (p ++ [a])).length) (ht : k ≤ (scan (q ++ [b])).length)
    (e : (window (scan (p ++ [a])) h 0).take k =
       (window (scan (q ++ [b])) h 0).take k) : a = b := by
  rw [seed_window hs hh,seed_window ht hh] at e
  exact seed_to_export hk e

theorem only_start (i : Nat) (hi : i < (scan p).length)
    (h : (scan p)[i] = nilD) : i = 0 := by
  have ne (a : Tok) : toDigit a ≠ nilD := by
    intro he
    exact Nat.ne_of_lt (digit_lt _) (congrArg Fin.val he)
  have absent : nilD ∉ body p := by
    clear h hi
    induction p with
    | nil => simp [body]
    | cons a p ih =>
      have hn : nilD ∉ digits (word a) := by
        intro e
        obtain ⟨t,_,ht⟩ := List.mem_map.mp e
        exact ne t ht
      simp [body,hn,ih,show nilD ≠ consD by decide]
  have hs : scan p = nilD :: (body p).reverse := by simp [scan,view_body]
  rw [hs] at hi
  obtain ⟨l,hl⟩ := List.getElem?_eq_some_iff.mp
    (show (scan p)[i]? = some nilD by exact (List.getElem?_eq_getElem _).trans (congrArg some h))
  have g : (nilD :: (body p).reverse)[i]? = some nilD := by
    rw [← hs,List.getElem?_eq_getElem l,hl]
  cases i with
  | zero => rfl
  | succ i =>
    rw [List.getElem?_cons_succ] at g
    exact False.elim (absent (List.mem_reverse.mp (List.mem_of_getElem? g)))

theorem seed_rigid {P : List Fm} (hp : a ∈ P)
    (hk : a.len+2 ≤ k) (hh : k ≤ h) (hs : k ≤ (scan (p ++ [a])).length)
    (ht : k ≤ (scan (q ++ [b])).length)
    (hm : w ∈ pieces (scan (p ++ [a])) h)
    (e : w.take k = (window (scan (q ++ [b])) h 0).take k) : b ∈ P := by
  obtain ⟨i,hi,_,rfl⟩ := mem_pieces.mp hm
  have hpos : 0 < k := by omega
  have hz : i = 0 := by
    apply only_start i hi
    have z := congrArg (fun v : List Digit => v[0]?) e
    have readAt (r : List Digit) (j : Nat) (hj : j < r.length) :
        ((window r h j).take k)[0]? = some r[j] := by
      have hw : 0 < (List.take k (window r h j)).length := by
        rw [List.length_take,window_length]; omega
      rw [List.getElem?_eq_getElem hw,List.getElem_take,in_window (by omega) (by omega)]
      rfl
    change ((window _ h i).take k)[0]? = ((window _ h 0).take k)[0]? at z
    rw [readAt _ _ hi,readAt _ _ (by omega),Option.some.injEq] at z
    have hnil : (scan (q ++ [b]))[0]? = some nilD := by rw [scan_end]; rfl
    rw [List.getElem?_eq_getElem (by omega),Option.some.injEq] at hnil
    exact z.trans hnil
  subst i
  rw [← window_export hk hh hs ht e]
  exact hp

end Blocks.Rank

