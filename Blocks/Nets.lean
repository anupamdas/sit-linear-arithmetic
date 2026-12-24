import Blocks.Composition

/-! # Density forced by successful verification

An interval of length m has a d-net of transitions if every integer
point of the interval lies within distance d of a bit change of the
tape. The three lemmas cover mask runs, page checkpoints and the first
piece of each lemma. They refer to the actual global integers supplied
as witnesses. -/
namespace Blocks.Graph
open SIT Blocks.Stream Blocks.Search Blocks.Rank

def Net (t a m d : Nat) : Prop :=
  ∀ i, i ≤ m → ∃ j, Tape.flip t j ∧ j ≤ a+i+d ∧ a+i ≤ j+d

variable {vs ws pre post : List Vertex} {v : Vertex}
  {t : TapeSet} {i j k x a m n h d b r : Nat}

theorem Net.shorten (z : Net x a m d) (e : n ≤ m) : Net x a n d :=
  fun _ hn => z _ (Nat.le_trans hn e)

theorem Net.relax (z : Net x a m d) (e : d ≤ k) : Net x a m k := by
  intro i hi
  obtain ⟨j,g,h,h'⟩ := z _ hi
  exact ⟨j,g,by omega,by omega⟩

theorem Net.breaks (z : Net x a m d) (ha : a ≤ b) (hb : b+2*d ≤ a+m) :
    ∃ j, b ≤ j ∧ j ≤ b+2*d ∧ Tape.flip x j := by
  obtain ⟨j,g,h,h'⟩ := z (b+d-a) (by omega)
  exact ⟨j,by omega,by omega,g⟩

theorem mask (g : Accepted (pre ++ v::post) t) :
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

theorem run_net (g : Accepted (pre ++ vs ++ post) t) (nz : vs ≠ [])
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
  have f := mask (v := u) (pre := pre ++ l) (post := r ++ post)
    (show Accepted ((pre ++ l) ++ u::(r ++ post)) t from by simpa [eq] using g)
  rw [size_cat] at f
  exact ⟨_,f,by omega,by omega⟩

def localRank (t : TapeSet) (pre : List Vertex) (v : Vertex) : Tables :=
  let z := slice t (size pre) (space v)
  ⟨z.dict,z.group,z.page⟩

theorem correct (g : Accepted (pre ++ v::post) t) (e : v.link = false) :
    Rank.Correct (scan v.seg.lines) (localRank t pre v) := by
  have s := (g.2 pre v post rfl).2.2
  rw [e,if_neg Bool.false_ne_true] at s
  exact s

def view (v : Vertex) := scan v.seg.lines

theorem view_length (v : Vertex) : (view v).length = space v+1 := scan_length _

theorem page_step (g : Accepted (pre ++ v::post) t) (e : v.link = false)
    (hi : i ≤ space v) (hd : R (view v) ∣ i) :
    ∃ j < bits (view v).length + 2, Tape.flip t.page (32*size pre + (8*i+j)) := by
  have z := correct g e
  obtain ⟨j,hj,hf⟩ := page_flips z.dict z.glaw z.plaw
    (show i < (view v).length by rw [view_length]; omega) hd
  refine ⟨j,hj,read_flip (w := 32*space v) hf ?_⟩
  change j < bits (view v).length + 2 at hj
  have := bits_le (view v).length
  have := view_length v
  have : 3 ≤ space v := span_ge _
  omega

theorem page_net (g : Accepted (pre ++ v::post) t) (e : v.link = false) :
    Net t.page (32*size pre) (8*space v) (8*R (view v)) := by
  intro i hi
  let z := aligned (R (view v)) (i/8)
  have hu : z ≤ i/8 := aligned_le ..
  have hl : i/8 < z + R (view v) := aligned_lt (R_pos _) _
  obtain ⟨j,hj,hf⟩ := page_step g e (i := z) (by omega) (aligned_dvd ..)
  have hh : bits (view v).length + 3 ≤ R (view v) :=
    Nat.le_trans (group_ge _) (group_page _)
  exact ⟨_,hf,by omega,by omega⟩

theorem row_step (g : Accepted (pre ++ v::post) t) (e : v.link = false)
    (hh : 1 < depth v.seg) (hi : i ≤ depth v.seg) :
    ∃ j < cw (depth v.seg), Tape.flip t.dict
      (32*size pre + (addr (depth v.seg) (key0 v.seg) i + j)) := by
  obtain ⟨j,hj,hf⟩ := row_flips (correct g e).dict hh (first_piece v.seg) hi
  change j < bits (3*depth v.seg+1) at hj
  refine ⟨j,Nat.lt_succ_of_lt hj,read_flip (w := 32*space v) hf ?_⟩
  have he := cap (n := (view v).length) hh (plen (first_piece v.seg))
    (j := i) (by rw [plen (first_piece v.seg)]; exact hi)
  rw [plen (first_piece v.seg)] at he
  change addr (depth v.seg) (key0 v.seg) i + (bits (3*depth v.seg+1)+1) ≤ (view v).length at he
  rw [view_length] at he
  have : 3 ≤ space v := span_ge _
  omega

def hop (h b : Nat) := cw h * b

theorem row_bound (hb : h+2 ≤ b) (hj : j ≤ h)
    (law : ∀ l ≤ h, ∃ k < cw h, Tape.flip x (a + (addr h b l + k)))
    (hi : addr h b 0 ≤ i) (hf : i ≤ addr h b j) :
    ∃ l, Tape.flip x l ∧ l ≤ a+i+2*hop h b ∧ a+i ≤ l+2*hop h b := by
  have hc : cw h ≤ hop h b := Nat.le_mul_of_pos_right _ (by omega)
  induction j with
  | zero =>
    obtain ⟨k,hk,flip⟩ := law 0 hj
    exact ⟨_,flip,by omega,by omega⟩
  | succ j ih =>
    by_cases h' : i ≤ addr h b j
    · exact ih (by omega) h'
    obtain ⟨k,hk,flip⟩ := law j (by omega)
    have hn : addr h b (j+1) ≤ addr h b j+2*hop h b := by
      rw [address_step,hop,Nat.mul_left_comm 2]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    exact ⟨_,flip,by omega,by omega⟩

def rowOrigin (a h b : Nat) := a + addr h b 0

theorem row_net (g : Accepted (pre ++ v::post) t) (e : v.link = false)
    (hh : 1 < depth v.seg) :
    let h := depth v.seg
    let b := key0 v.seg
    Net t.dict (rowOrigin (32*size pre) h b) (h*hop h b) (2*hop h b) := by
  let h := depth v.seg
  let b := key0 v.seg
  have hb : h+2 ≤ b := by
    have u := key_linear (window0 v.seg)
    rw [plen (first_piece v.seg)] at u
    change 152*h ≤ b at u
    change 1 < h at hh
    omega
  have endpt : addr h b 0 + h*hop h b ≤ addr h b h := by
    rw [address_formula,address_formula,hop,show h*(cw h*b) = cw h*h*b by ac_rfl]
    simp only [tri,Nat.zero_add,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    omega
  dsimp only
  intro i hi
  obtain ⟨l,fl,p,q⟩ := row_bound hb (Nat.le_refl h) (fun _ hk => row_step g e hh hk)
    (i := addr h b 0+i) (Nat.le_add_right _ _) (Nat.le_trans (Nat.add_le_add_left hi _) endpt)
  change ∃ j, Tape.flip t.dict j ∧ j ≤ 32*size pre+addr h b 0+i+2*hop h b ∧
    32*size pre+addr h b 0+i ≤ j+2*hop h b
  exact ⟨l,fl,by omega,by omega⟩

end Blocks.Graph

