import Blocks.Pack

/-!
# A bit bound for the generated trial

For sufficiently large proofs a width of twice the binary length
plus one suffices. All parameters of the finite search fit the
same k with k*l bounded by a fixed multiple of the printed size.
-/

namespace Blocks.Search
open SIT SIT.Form SIT.Replay SIT.Marking

variable {p : List Fm} {t l m r d L R : Nat}

def width (l : Nat) := 2*l+1
def allowance (d : Nat) := 170+250*d

theorem literal_estimate (ht : 1 ≤ t) (hs : l*(t*r) ≤ 10*m)
    (h : L ≤ (t+1)*(2*r)) : l*L ≤ 40*m := by
  have e : L ≤ 4*(t*r) := by
    calc
      L ≤ (t+1)*(2*r) := h
      _ ≤ (2*t)*(2*r) := Nat.mul_le_mul_right _ (by omega)
      _ = 4*(t*r) := by rw [show 4 = 2*2 by rfl]; ac_rfl
  calc
    l*L ≤ l*(4*(t*r)) := Nat.mul_le_mul_left _ e
    _ = 4*(l*(t*r)) := by ac_rfl
    _ ≤ 40*m := by omega

theorem record_estimate (hl : 1 ≤ l) (ht : l ≤ t) (hs : l*(t*r) ≤ 10*m)
    (h : R ≤ d*r) : l*(field (width l)*R) ≤ 250*d*m := by
  have he : field (width l) ≤ 25*t := by unfold field width; omega
  calc
    l*(field (width l)*R) ≤ l*((25*t)*(d*r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul he h)
    _ = (25*d)*(l*(t*r)) := by ac_rfl
    _ ≤ (25*d)*(10*m) := Nat.mul_le_mul_left _ hs
    _ = 250*d*m := by rw [show 250 = 25*10 by rfl]; ac_rfl

theorem space_estimate (hl : 1 ≤ l) (ht : l ≤ t) (hm : l*t ≤ m)
    (hs : l*(t*r) ≤ 10*m) (h : L ≤ (t+1)*(2*r)) (hr : R ≤ d*r) :
    l*(t + width l + (4*L+1) + field (width l)*R) ≤ allowance d * m := by
  have h1 := literal_estimate (by omega : 1 ≤ t) hs h
  have h2 := record_estimate (by omega) ht hs hr
  have h3 := Nat.mul_le_mul_left l (show width l ≤ 7*t by unfold width; omega)
  have h4 : l*(7*t) = 7*(l*t) := by ac_rfl
  have h5 : l ≤ l*t := Nat.le_mul_of_pos_right _ (by omega)
  rw [h4] at h3
  rw [allowance,Nat.add_mul 170,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,
    Nat.mul_one,show l*(4*L) = 4*(l*L) by ac_rfl]
  omega

theorem address_estimate (hl : 24 ≤ l) (hm : m < 2^l) (hp : 0 < m)
    (hr : R ≤ d*r) (hd : d ≤ 2^l) (h : l*L ≤ 40*m) (hrt : r ≤ m) :
    1+L+R ≤ 2^width l ∧ 2*m ≤ 2^width l := by
  have h1 : L ≤ l*L := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : R ≤ 2^l*m := Nat.le_trans hr (Nat.mul_le_mul hd hrt)
  have h3 : 41 ≤ 2^l :=
    Nat.le_trans (by decide : 41 ≤ 2^6) (Nat.pow_le_pow_right (by decide) (by omega))
  have h4 := Nat.mul_le_mul_right m h3
  have h5 := Nat.mul_le_mul_left (2^l) (Nat.le_of_lt hm)
  rw [width,Nat.two_mul,Nat.pow_succ,Nat.pow_add]
  omega

theorem long_count (p : List Fm) (t : Nat) : (long t p).length ≤ cost weight p := by
  apply Nat.le_trans (List.length_filter_le _ _)
  induction p with
  | nil => exact Nat.le_refl _
  | cons a p ih =>
    rw [List.length_cons,cost,weight]
    omega

def threshold := max 24 (reach+1)

theorem factor_estimate (h : threshold ≤ l) : recordFactor ≤ 2^l :=
  Nat.le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide)
    (Nat.le_trans (Nat.le_max_right _ _) h))

theorem board_estimate (h : threshold ≤ bits (cost weight p))
    (s : Saving p (bits (cost weight p)) t) :
    (board (literals t p) (records t p)).length ≤ 2^width (bits (cost weight p)) ∧
    2 * cost weight p ≤ 2^width (bits (cost weight p)) := by
  have hl : 24 ≤ bits (cost weight p) := Nat.le_trans (Nat.le_max_left ..) h
  have tpos : 1 ≤ t := Nat.le_trans (bits_pos _) s.lo
  have hp := Nat.lt_of_lt_of_le (Nat.mul_pos (bits_pos _) tpos) s.hi
  have hlit := literal_estimate tpos s.total (literals_cost _ _)
  have leaf := Nat.le_trans (Nat.mul_le_mul_left (bits (cost weight p))
    (leaves_length (literals t p))) hlit
  have a := address_estimate hl (bits_up _) hp (records_length _ _)
    (factor_estimate h) leaf (long_count p t)
  rw [board,List.length_cons,List.length_append,
      Nat.add_comm _ 1,← Nat.add_assoc]
  exact a

def budget (t : Nat) (p : List Fm) :=
  let w := width (bits (cost weight p))
  t+w+(4*cost weight (literals t p)+1)+field w*(records t p).length

def trial (t : Nat) (p : List Fm) :=
  formTrial (width (bits (cost weight p))) (literals t p) (records t p)

theorem budget_ge (t : Nat) (p : List Fm) : t ≤ budget t p := by simp only [budget]; omega

theorem budget_estimate (s : Saving p (bits (cost weight p)) t) :
    bits (cost weight p) * budget t p ≤ allowance recordFactor * cost weight p :=
  space_estimate (bits_pos _) s.lo s.hi s.total (literals_cost t p) (records_length t p)

theorem data_ok (h : threshold ≤ bits (cost weight p))
    (s : Saving p (bits (cost weight p)) t) :
    ∀ u ∈ render (literals t p) (records t p), Fits (width (bits (cost weight p))) u :=
  rows_fit (generated _ _) (board_estimate h s).1
    (fun _ ha => Nat.lt_of_lt_of_le (record_len ha) (board_estimate h s).2)

theorem trial_budget (h : threshold ≤ bits (cost weight p))
    (s : Saving p (bits (cost weight p)) t) :
    (trial t p).Small (budget t p) := by
  exact trial_small (data_ok h s) (by simp only [budget]; omega)
    (by simp only [budget]; omega) (by simp only [budget]; omega)

theorem trim_visible (h : threshold ≤ bits (cost weight p))
    (s : Saving p (bits (cost weight p)) t) {a : Fm} (ha : a ∈ p) :
    (trim t p a).len ≤ budget t p ∨ (trial t p).Shows (trim t p a) := by
  rcases seen a p t with hs|hs
  · exact .inl (Nat.le_trans hs (budget_ge _ _))
  apply Or.inr
  apply trial_shows (data_ok h s) (generated _ _) hs
  have hl : a.len < cost weight p := member_weight ha
  have hb := (board_estimate h s).2
  apply Nat.lt_of_lt_of_le (height_lt_len _)
  have ht : (trim t p a).len ≤ 2*a.len := by
    unfold trim
    split
    · omega
    · exact prune_len _ _
  omega

end Blocks.Search

