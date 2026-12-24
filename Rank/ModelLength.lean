import Rank.ScanningTools

/-!
# Length, shifts and bit equality below a length
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {x y z n : m.X}


theorem lzero (m : Engine) : m.R.len (0:m.X) = 0 := m.basic.len_zero
theorem lone (m : Engine) : m.R.len (1:m.X) = 1 := m.basic.len_one
theorem leven (e : x ≠ 0) : m.R.len (x+x) = m.R.len x+1 := m.basic.len_even x e
theorem lodd (x : m.X) : m.R.len (x+x+1) = m.R.len x+1 := m.basic.len_odd x
theorem ldouble (e : 0 < x) : m.R.len (2*x) = m.R.len x+1 := by
  rw [two_mul]; exact leven e.ne'
theorem ldouble1 (x : m.X) : m.R.len (2*x+1) = m.R.len x+1 := by
  rw [two_mul]; exact lodd _
theorem lmono (e : x ≤ y) : m.R.len x ≤ m.R.len y := m.basic.len_mono e
theorem lreflect (e : m.R.len x < m.R.len y) : x < y :=
  lt_of_not_ge (fun t => e (lmono t))
theorem lle_self (x : m.X) : m.R.len x ≤ x := Blocks.Weak.len_le m.basic m.poly x
theorem lpos (e : 0 < x) : 0 < m.R.len x := by
  have a := lmono (pos_iff.mp e)
  rw [lone] at a
  exact pos_iff.mpr a
theorem ls (x : m.X) : m.R.len (x+1) ≤ m.R.len x+1 := by
  rw [← lodd]
  exact lmono (by gcongr; exact le_self_add)
theorem lprod (x y : m.X) : m.R.len (x*y) ≤ m.R.len x + m.R.len y :=
  Blocks.Weak.upper m.basic m.poly x y
theorem lprod_lower (hx : 0 < x) (hy : 0 < y) :
    m.R.len x + m.R.len y ≤ m.R.len (x*y)+1 :=
  Blocks.Weak.lower m.basic m.poly hx.ne' hy.ne'
theorem hfloor (x : m.X) :
    2*m.R.half x ≤ x ∧ x ≤ 2*m.R.half x+1 := by
  rw [two_mul]
  rcases (show m.R.half x + m.R.half x = x ∨ m.R.half x + m.R.half x + 1 = x
    from (m.basic.half_iff _ x).mp rfl) with h|h <;> constructor <;> counting
theorem hle (x : m.X) : m.R.half x ≤ x := by
  obtain ⟨a,_⟩ := hfloor x
  counting [nn (m.R.half x)]
theorem msp0 (x : m.X) : m.R.msp x 0 = x := m.basic.msp_zero _
theorem msps (x y : m.X) : m.R.msp x (y+1) = m.R.half (m.R.msp x y) := m.basic.msp_succ ..
theorem cut (e : m.R.len x ≤ y) : m.R.msp x y = 0 := Blocks.cut_msp m.basic e

theorem shift_eq (x i : m.X) :
    m.R.msp x i = 2*m.R.msp x (i+1) ∨ m.R.msp x i = 2*m.R.msp x (i+1)+1 := by
  rw [msps,two_mul]
  exact ((m.basic.half_iff _ (m.R.msp x i)).mp rfl).imp Eq.symm Eq.symm

theorem lcut (x i : m.X) (h : i ≤ m.R.len x) : m.R.len (m.R.msp x i)+i = m.R.len x := by
  let F (k : m.X) := m.R.len (m.R.msp x k)+k = m.R.len x
  have ok : m.Scan F := by unfold F; scanning
  refine ok.step_induction ((length_small x).mono h) (by simp [F,msp0]) ?_
  intro j g q
  unfold F at *
  have ne : m.R.msp x j ≠ 0 := by
    intro e
    rw [e,lzero] at q
    counting
  have l : m.R.len (m.R.msp x j) = m.R.len (m.R.half (m.R.msp x j))+1 :=
    Blocks.Weak.half_len m.basic ne
  rw [msps]
  counting

theorem l32 (m : Engine) : m.R.len (32 : m.X) = 6 := by
  have e : (32:m.X) = 2*(2*(2*(2*(2*1)))) := by norm_num
  rw [e,ldouble (by norm_num),ldouble (by norm_num),ldouble (by norm_num),
    ldouble (by norm_num),ldouble (by norm_num),lone]
  norm_num

theorem msp_add (x i j : m.X) (hj : Small j) :
    m.R.msp x (i+j) = m.R.msp (m.R.msp x i) j := by
  have f : m.Scan (fun t => m.R.msp x (i+t) = m.R.msp (m.R.msp x i) t) := by scanning
  exact f.step_induction hj (by rw [add_zero,msp0]) (by
    intro t _ ih
    rw [← add_assoc,msps,msps _ t,ih])

theorem bit_limit (h : Sharp.Bit m.R x y) : y < m.R.len x := by
  intro e
  have a : m.R.msp x y = m.R.msp x (y+1) + m.R.msp x (y+1) + 1 := h
  rw [cut e] at a
  exact m.disc.succ_ne_zero _ a.symm

theorem bit_shift (x i j : m.X) (hj : Small j) :
    Sharp.Bit m.R (m.R.msp x i) j ↔ Sharp.Bit m.R x (i+j) := by
  change (m.R.msp (m.R.msp x i) j =
    m.R.msp (m.R.msp x i) (j+1)+m.R.msp (m.R.msp x i) (j+1)+1) ↔
    m.R.msp x (i+j) = m.R.msp x (i+j+1)+m.R.msp x (i+j+1)+1
  rw [add_assoc i j (1:m.X),msp_add x i j hj,msp_add x i (j+1) hj.succ]

theorem bit_ext (hx : m.R.len x ≤ n) (hy : m.R.len y ≤ n)
    (hn : Small n) (e : ∀ i, i < n → (Sharp.Bit m.R x i ↔ Sharp.Bit m.R y i)) :
    x = y := by
  have f : m.Scan (fun i => m.R.msp x i = m.R.msp y i) := by scanning
  suffices m.R.msp x 0 = m.R.msp y 0 by simpa only [msp0] using this
  refine f.down hn (nn _) ((cut hx).trans (cut hy).symm) ?_
  intro j _ hj r
  have g := e j hj
  change (m.R.msp x j = m.R.msp x (j+1)+m.R.msp x (j+1)+1) ↔
    m.R.msp y j = m.R.msp y (j+1)+m.R.msp y (j+1)+1 at g
  rw [← two_mul,← two_mul,r] at g
  rcases shift_eq x j with a|a <;> rcases shift_eq y j with b|b
  · rw [a,r,b]
  · have h := g.mpr b
    counting
  · rw [r] at a
    have h := g.mp a
    counting
  · rw [a,r,b]


end
end Rank.Engine

