import Equiv.WeakPowers

/-! No false payloads on a valid length certificate, already under
functional sharp PIND. The only induction in the verification of
payloads uses sharp bit comparison at indices below the mask length. -/
namespace Rank.Engine
open SIT SIT.FragBuss Blocks.Geometric
noncomputable section

variable {m : Engine} {i j v w x a b p t q : m.X}

theorem bit_mark (e : m.lang.boundary i v) :
    Sharp.Bit m.R x i ↔ Marked m.R x (v+1) := by
  obtain ⟨r,h,u⟩ := edge_remainder (edge_double e) x
  rw [show v+v+1+1 = (v+1)+(v+1) by ring] at u
  constructor
  · intro l
    have d : r < (v+1)+(v+1) := by
      rw [show v+1+(v+1) = v+v+1+1 by ring]
      exact next_iff.mpr (edge_le (edge_double e) h)
    refine ⟨_,r,u.symm,d,?_⟩
    change v+1 ≤ r
    by_contra! h
    have a := edge_floor e (q := 2*m.R.msp x (i+1)) (t := r) (x := x)
      (u.trans (by ring)) ((lmono (next_iff.mp h)).trans ((edge ..).mp e).1.le)
    have b := (test_bit ..).mp l
    counting
  · rintro ⟨u,r,s,h,l⟩
    change u*((v+1)+(v+1))+r=x at s
    change r < (v+1)+(v+1) at h
    change v+1 ≤ r at l
    obtain ⟨d,k⟩ := diff l
    have y : d < v+1 := by counting
    have z := (lmono (next_iff.mp y)).trans ((edge ..).mp e).1.le
    have a := edge_floor e (q := 2*u+1) (t := d) (x := x)
      (by rw [← s,← k]; ring) z
    have b := edge_floor (edge_double e) (q := u) (t := r) (x := x)
      (by rw [← s]; ring) (by
        rw [show (v+1)+(v+1) = v+v+1+1 by ring] at h
        exact (lmono (next_iff.mp h)).trans ((edge ..).mp (edge_double e)).1.le)
    rw [test_bit,a,b]

theorem value_reads (e : m.lang.boundary i v) (f : Value m.R t (v+1) a) :
    m.R.len a ≤ i ∧ ∀ s, s < i → (Sharp.Bit m.R t (i+s) ↔ Sharp.Bit m.R a s) := by
  obtain ⟨q,r,g,b,d⟩ := f
  change (q*(v+1)+a)*(v+1)+r = t at g
  have y := ((edge ..).mp e).1.le
  refine ⟨(lmono (next_iff.mp d)).trans y,?_⟩
  intro s l
  exact (high e ((edge_bound e).mono l.le) g.symm ((lmono (next_iff.mp b)).trans y)).trans
    (low e l (q := q) (t := a) rfl)

theorem index_step (e : m.lang.boundary i v) (f : m.lang.boundary j w)
    (s : Step m.R (v+1) a (w+1) j) : a = i := by
  have z := ((edge ..).mp e).2
  rcases s with ⟨h,g⟩|⟨h,g⟩
  · change v+1=(w+1)*(w+1) at h
    change a = j+j at g
    rw [h,square_length f] at z
    counting
  · change v+1=(w+1)*(w+1)+(w+1)*(w+1) at h
    change a=j+j+1 at g
    rw [h,leven (mul_pos (nonzero_edge f) (nonzero_edge f)).ne',square_length f] at z
    counting

def RightAt (x t i : m.X) :=
  Sharp.Bit m.R x i → ∀ s, s ≤ m.R.len x → s < i →
    (Sharp.Bit m.R t (i+s) ↔ Sharp.Bit m.R i s)

theorem right_value (e : m.lang.boundary i v) (r : RightAt x t i)
    (h : Marked m.R x (v+1)) (g : Value m.R t (v+1) a) : a = i := by
  have f := (bit_mark e).mpr h
  have y := value_reads e g
  refine bit_ext y.1 (lle_self i) (edge_bound e) ?_
  intro s l
  exact (y.2 s l).symm.trans (r f s (l.trans (bit_limit f)).le l)

theorem valid_right (g : Valid m.R x t) (h : Small i) : RightAt x t i := by
  have test : m.Scan (RightAt x t) := by unfold RightAt; scanning
  refine test.strong h ?_
  intro k _ ih b s _ l
  obtain ⟨u,e⟩ := edge_exists ((length_small x).mono (bit_limit b).le)
  obtain ⟨a,y,z⟩ := g (u+1) (powerActual e) ((bit_mark e).mp b)
  have f : a = k := by
    rcases z with ⟨h,d⟩|⟨q,c,hp,lt,mk,v,st⟩
    · change u+1 = 1 at h
      have r := ((edge ..).mp e).2
      rw [h,lone] at r
      change a = 0 at d
      counting
    obtain ⟨j,w,o,rfl⟩ := actualPower hp
    change w+1 < u+1 at lt
    have step : j < k := by
      by_contra! fail
      have a := edge_le o (((edge ..).mp e).1.le.trans fail)
      counting
    have d := right_value o (ih j step) mk v
    exact index_step e o (d ▸ st)
  exact f ▸ (value_reads e y).2 s l

theorem spec_sound (u : Spec m.R x i) : m.R.len x = i := by
  obtain ⟨p,h,lt,z,t,hp,mk,v,g⟩ := u
  obtain ⟨j,w,e,rfl⟩ := actualPower hp
  have q := right_value e (valid_right g (edge_bound e)) mk v
  obtain ⟨r,u⟩ := (edge ..).mp e
  have a := (lmono (next_iff.mp h)).trans r.le
  have b : m.R.len (w+1) ≤ m.R.len (x+x+1) := lmono lt
  rw [u,lodd] at b
  counting

end
end Rank.Engine
