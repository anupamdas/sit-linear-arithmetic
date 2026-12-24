import Blocks.Ordinary

/-!
# Density from genuine separator counts

The last page and last piece both contain the ordinary final separator.
Its count is positive on every nonempty reverse prefix of the last
piece. Thus we get a net even though field zero has value zero.
-/
namespace Blocks.Plain
open SIT Blocks.Stream Blocks.Search Blocks.Graph
open Blocks.Rank (R R_pos fwidth cw addr address_step address_formula cap
  tri key key_linear aligned aligned_dvd aligned_le aligned_lt
  group_ge group_page bits_le)

variable {vs ws pre post : List Vertex} {v : Vertex}
  {t : TapeSet} {i j k x a m n h d b r : Nat}

theorem mask_change (g : Pass .line (pre ++ v::post) t) :
    Tape.flip t.ends (size pre + (space v - 2)) := by
  have he : Tape.read t.ends (size pre) (space v) = endMask v.seg :=
    (g.2 pre _ post rfl).1
  have hs : 3 ≤ space v := span_ge _
  apply Stream.read_flip (w := space v) _ (by omega)
  rw [he,Tape.flip,endMask,Nat.testBit_two_pow,Nat.testBit_two_pow]
  change decide (space v-1 = space v-2) ≠ decide (space v-1 = space v-2+1)
  rw [decide_eq_true (show space v-1 = space v-2+1 by omega),
    decide_eq_false (show ¬space v-1 = space v-2 by omega)]
  decide

theorem run_net (g : Pass .line (pre ++ vs ++ post) t) (nz : vs ≠ [])
    (small : ∀ u ∈ vs, space u ≤ d) : Net t.ends (size pre) (size vs) d := by
  intro i hi
  have hpos : 0 < size vs := by
    cases vs with
    | nil => contradiction
    | cons v vs =>
      have : 3 ≤ space v := span_ge _
      rw [size_cons]
      omega
  obtain ⟨l,u,r,k,eq,hk,he⟩ := cover (w := 1) (vs := vs) (i := i-1) (by omega)
  rw [Nat.one_mul] at hk he
  have h := small u (by rw [eq]; simp)
  have : 3 ≤ space u := span_ge _
  have f := mask_change (v := u) (pre := pre ++ l) (post := r ++ post)
    (show Pass .line ((pre ++ l) ++ u::(r ++ post)) t from by simpa [eq] using g)
  rw [size_cat] at f
  exact ⟨_,f,by omega,by omega⟩


theorem page_step (g : Pass .line (pre ++ v::post) t) (e : v.link = false)
    (hi : i < space v) (hd : R (text v.seg) ∣ i) :
    ∃ j < bits (text v.seg).length + 2, Tape.flip t.page (32*size pre + (8*i+j)) := by
  have h : i < (text v.seg).length := by rw [text_length]; exact hi
  obtain ⟨j,hj,hf⟩ := (g.test e).page_changed h hd (page_positive h)
  have hs : (text v.seg).length = space v := text_length _
  refine ⟨j,hj,read_flip (w := 32*space v) hf ?_⟩
  have := bits_le (text v.seg).length
  omega

theorem page_net (g : Pass .line (pre ++ v::post) t) (e : v.link = false) :
    Net t.page (32*size pre) (8*space v) (8*R (text v.seg)) := by
  intro i hi
  have : 3 ≤ space v := span_ge _
  let z := aligned (R (text v.seg)) ((i-1)/8)
  have hu : z ≤ (i-1)/8 := aligned_le ..
  have hl : (i-1)/8 < z + R (text v.seg) := aligned_lt (R_pos _) _
  obtain ⟨j,hj,hf⟩ := page_step g e (i := z) (by omega) (aligned_dvd ..)
  have hh : bits (text v.seg).length + 3 ≤ R (text v.seg) :=
    Nat.le_trans (group_ge _) (group_page _)
  exact ⟨_,hf,by omega,by omega⟩

theorem piece_step (g : Pass .line (pre ++ v::post) t) (e : v.link = false)
    (hh : 1 < width v.seg) (pos : 0 < i) (hi : i ≤ width v.seg) :
    ∃ j < cw (width v.seg), Tape.flip t.dict
      (32*size pre + (addr (width v.seg) (lastKey v.seg) i + j)) := by
  obtain ⟨j,hj,hf⟩ := changeAt .line (g.test e).dict hh (part v.seg) hi (last_positive pos)
  change j < bits (3*width v.seg+1) at hj
  refine ⟨j,Nat.lt_succ_of_lt hj,read_flip (w := 32*space v) hf ?_⟩
  have he := cap (n := (text v.seg).length) hh (last_length v.seg)
    (j := i) (by rw [last_length]; exact hi)
  rw [last_length] at he
  change addr (width v.seg) (lastKey v.seg) i +
    (bits (3*width v.seg+1)+1) ≤ (text v.seg).length at he
  rw [text_length] at he
  unfold space
  omega

theorem bound_row (hb : h+2 ≤ b) (hp : 1 < h) (hj : j ≤ h)
    (law : ∀ l, 0 < l → l ≤ h → ∃ k < cw h, Tape.flip x (a + (addr h b l + k)))
    (hi : addr h b 0 ≤ i) (hf : i ≤ addr h b j) :
    ∃ l, Tape.flip x l ∧ l ≤ a+i+2*hop h b ∧ a+i ≤ l+2*hop h b := by
  have hc : cw h ≤ hop h b := Nat.le_mul_of_pos_right _ (by omega)
  induction j with
  | zero =>
    obtain ⟨k,hk,flip⟩ := law 1 (by omega) (by omega)
    have nm : addr h b 0 ≤ addr h b 1 := by rw [show 1 = 0+1 from rfl,address_step]; omega
    have hn : addr h b 1 + cw h ≤ addr h b 0+2*hop h b := by
      rw [show 1 = 0+1 from rfl,address_step,hop,Nat.mul_left_comm 2, Nat.add_assoc]
      rw [← Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    exact ⟨_,flip,by omega,by omega⟩
  | succ j ih =>
    by_cases h' : i ≤ addr h b j
    · exact ih (by omega) h'
    obtain ⟨k,hk,flip⟩ := law (j+1) (by omega) hj
    have hn : addr h b (j+1)+cw h ≤ addr h b j+2*hop h b := by
      rw [address_step,hop,Nat.mul_left_comm 2,Nat.add_assoc,← Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    exact ⟨_,flip,by omega,by omega⟩

theorem piece_net (g : Pass .line (pre ++ v::post) t) (e : v.link = false)
    (hh : 1 < width v.seg) :
    let h := width v.seg
    let b := lastKey v.seg
    Net t.dict (rowOrigin (32*size pre) h b) (h*hop h b) (2*hop h b) := by
  let h := width v.seg
  let b := lastKey v.seg
  have hb : h+2 ≤ b := by
    have u := key_linear (ending v.seg)
    rw [last_length] at u
    change 152*h ≤ b at u
    change 1 < h at hh
    omega
  have endpt : addr h b 0 + h*hop h b ≤ addr h b h := by
    rw [address_formula,address_formula,hop,show h*(cw h*b) = cw h*h*b by ac_rfl]
    simp only [tri,Nat.zero_add,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    omega
  dsimp only
  intro i hi
  obtain ⟨l,fl,p,q⟩ := bound_row hb hh (Nat.le_refl h) (fun _ hp hk => piece_step g e hh hp hk)
    (i := addr h b 0+i) (Nat.le_add_right _ _) (Nat.le_trans (Nat.add_le_add_left hi _) endpt)
  change ∃ j, Tape.flip t.dict j ∧ j ≤ 32*size pre+addr h b 0+i+2*hop h b ∧
    32*size pre+addr h b 0+i ≤ j+2*hop h b
  exact ⟨l,fl,by omega,by omega⟩

end Blocks.Plain

