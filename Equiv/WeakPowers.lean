import Rank.Glue
import Blocks.LengthSpec

/-! Divisor powers agree with genuine length boundaries using only
sharp polynomial induction. No exponentiation or bit comprehension. -/
namespace Rank.Engine
open SIT SIT.FragBuss Blocks.Geometric
noncomputable section

variable {m : Engine} {i j v w x a b p : m.X}

theorem bit0_false (j : m.X) : ¬Sharp.Bit m.R 0 j :=
  fun h => (not_lt.mpr (nn j)) (by simpa only [lzero] using bit_limit h)

theorem powerFactor (g : 0 < x) :
    ∃ (j v d : m.X), m.lang.boundary j v ∧ x = (2*d+1)*(v+1) := by
  have found : ∃ i, Sharp.Bit m.R x i := by
    by_contra h
    apply g.ne'
    apply bit_ext (le_refl _) (by rw [lzero]; exact nn _) (length_small _)
    exact fun j _ => iff_of_false (fun b => h ⟨_,b⟩) (bit0_false j)
  obtain ⟨i,hi⟩ := found
  have scan : m.Scan (fun k => Sharp.Bit m.R x k) := by scanning
  obtain ⟨j,_,hj,l⟩ := scan.least ((length_small x).mono (bit_limit hi).le) hi
  obtain ⟨v,e⟩ := edge_exists ((length_small x).mono (bit_limit hj).le)
  obtain ⟨t,ht,eq⟩ := edge_remainder e x
  have z : t = 0 := by
    refine bit_ext ht ((lzero m).le.trans (nn _)) (edge_bound e) ?_
    exact fun k g => iff_of_false (fun b => l k g ((low e g eq).mpr b)) (bit0_false k)
  rw [z,add_zero,(test_bit ..).mp hj] at eq
  exact ⟨j,v,_,e,eq⟩

theorem odd_ne_double (a b : m.X) : 2*a+1 ≠ b+b := by
  intro f
  rcases le_or_gt b a with h|h
  · counting
  · counting

theorem actualPower (h : Power m.R p) :
    ∃ j v : m.X, m.lang.boundary j v ∧ p = v+1 := by
  obtain ⟨j,v,d,e,f⟩ := powerFactor (lt_of_le_of_ne (nn p) (Ne.symm h.1))
  rcases h.2 _ ⟨_,f.symm⟩ with r|⟨b,r⟩
  · change 2*d+1 = 1 at r
    rw [r,one_mul] at f
    exact ⟨_,_,e,f⟩
  exact (odd_ne_double d b r.symm).elim

theorem nonzero_edge (_e : m.lang.boundary i v) : 0 < v+1 :=
  by counting [nn v]

theorem powerActual (e : m.lang.boundary i v) : Power m.R (v+1) := by
  refine ⟨(nonzero_edge e).ne',?_⟩
  rintro a ⟨b,hb⟩
  change a*b = v+1 at hb
  have g : 0 < b := by
    apply lt_of_le_of_ne (nn _)
    intro z
    rw [← z,mul_zero] at hb
    exact (nonzero_edge e).ne hb
  rcases (show m.R.half a + m.R.half a = a ∨ m.R.half a + m.R.half a + 1 = a
    from (m.basic.half_iff _ a).mp rfl) with t|t
  · exact Or.inr ⟨_,t⟩
  left
  obtain ⟨j,w,d,f,rfl⟩ := powerFactor g
  let c := m.R.half a
  change c+c+1 = a at t
  have y : v+1 = (2*(2*c*d+c+d)+1)*(w+1)+0 := by
    rw [← hb,← t]
    ring
  have z : i ≤ j := by
    by_contra! h
    have r := high f (i := 0) ((edge_bound f).mono (nn _)) y ((lzero m).le.trans (nn _))
    rw [add_zero] at r
    apply bit0_false j
    apply (low e h (x := v+1) (q := 1) (t := 0) (by simp)).mp
    apply r.mpr
    rw [test_bit,msps _ 0,msp0]
    have w : m.R.half (2*(2*c*d+c+d)+1) = 2*c*d+c+d :=
      Eq.symm ((m.basic.half_iff _ _).mpr (Or.inr (by rw [two_mul (2*c*d+c+d)]; rfl)))
    rw [w]
  have vw : v ≤ w := edge_le f (((edge ..).mp e).1.le.trans z)
  have ub : w+1 ≤ (2*d+1)*(w+1) := by
    exact le_mul_of_one_le_left (nn _) (by counting [nn d])
  have l : a ≤ 1 := by
    apply le_of_mul_le_mul_right _ (nonzero_edge f)
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left ub (nn a)).trans (hb.le.trans (by gcongr))
  exact l.antisymm (by rw [← t]; counting [nn c])

theorem square_length (e : m.lang.boundary i v) :
    m.R.len ((v+1)*(v+1)) = i+i+1 := by
  have l := ((edge ..).mp e).2
  have b : v+1 ≤ (v+1)*(v+1) := le_mul_of_one_le_left (nn _) (pos_iff.mp (nonzero_edge e))
  have g := lmono b
  rw [l] at g
  have f := lcut ((v+1)*(v+1)) i (le_self_add.trans g)
  rw [edge_floor e (q := v+1) (t := 0) (by rw [add_zero]) ((lzero m).le.trans (nn _)),l] at f
  counting

end
end Rank.Engine
