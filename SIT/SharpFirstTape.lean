import SIT.SharpPool
import SIT.SharpMarks
import SIT.SharpPad

/-! # A polynomially bounded sorted first tape for every internal proof word -/
namespace SIT.Sharp.Slots
noncomputable section
open FragBuss FragDef FragCheck.Pattern Semantics FragLengthGraph

variable {m : World} {p b : m.R.Word} {d : Nat}

def order (d : Nat) := d + Marking.guardHeight lengthF + 9
def paths (m : World) (d : Nat) := pool m (order d)
def copies (d : Nat) := (FragTable.paths (order d)).length
def slots (p : m.R.Word) (d : Nat) := Key p (paths m d) m.O.zero
def cells (p : m.R.Word) (d : Nat) := region p (paths m d)
def scan (m : World) (n w z : m.D) := Cell m.O z (m.R.emb 16) (m.O.succ n) w

def Tape (p : m.R.Word) (d : Nat) (z w : m.D) :=
  Queue.Indexed m.O z (m.R.emb 16) (cells p d) (lengths m (slots p d))
    (letters m (slots p d)) (scan m (cells p d) w z)

theorem retained (h : Mark.retained lengthF p d b) : ∃ i, slots p d i b :=
  represented.mpr (Mark.retained_subset h)

theorem line (d : Nat) (h : m.stream.member p b) : ∃ i, slots p d i b :=
  retained (Mark.line_retained _ d h)

theorem size_code (p : m.R.Word) : m.O.le m.O.one (m.O.len p.code) := by
  change m.M.le m.O.one (m.h.lenOps.len p.code)
  rw [(size_jump p).code_len p,m.h.add_eq,m.h.emb_one,m.h.discrete.add_comm]
  exact le_add m.h _ _

theorem bound (p : m.R.Word) (d : Nat) :
    m.O.le (m.O.succ (cells p d)) (m.O.mul (m.R.emb (copies d+16)) (m.O.len p.code)) ∧
    m.O.le (m.R.emb 16) (m.O.mul (m.R.emb (copies d+16)) (m.O.len p.code)) := by
  have lo := mul_l m.h (m.R.emb 16) (size_code p)
  rw [m.h.discrete.mul_one] at lo
  have pos : m.O.le m.O.one (m.R.emb 16) := by
    rw [← m.h.emb_one]; exact (m.R.le ..).mpr (by decide)
  have e : m.O.mul (m.R.emb (copies d + 16)) (m.O.len p.code) =
      m.O.add (m.O.mul (m.R.emb (copies d)) (m.O.len p.code))
        (m.O.mul (m.R.emb 16) (m.O.len p.code)) := by
    rw [← m.h.mul_eq,← m.R.add_emb,m.R.add_mul,m.h.add_eq,m.h.mul_eq,m.h.mul_eq]
  rw [e]
  have h : (paths m d).length = copies d := List.length_map _
  constructor
  · unfold cells region
    rw [h]
    exact LocalCount.add_mono m.h (mul_l m.h _ (size_bound p)) (m.h.discrete.trans pos lo)
  · rw [m.h.discrete.add_comm]
    exact m.h.discrete.trans lo (le_add m.h _ _)

theorem width : m.O.len (m.R.emb 16) = m.R.emb 5 := by
  change m.h.lenOps.len _ = _
  rw [(jump16 m.h).2,m.R.add_emb]

theorem tape (p : m.R.Word) (d : Nat) :
    ∃ z w : m.D, m.O.len z = m.O.mul (m.R.emb (copies d+16)) (m.O.len p.code) ∧
      m.O.le (m.O.len w) (m.O.mul (m.O.succ (cells p d)) (m.R.emb 5)) ∧ Tape p d z w := by
  obtain ⟨z,ez⟩ := Budget.exact_pad m.h p.code (copies d+16)
  obtain ⟨small,cap⟩ := bound p d
  rw [← ez] at small cap
  have raw := source p (paths m d) cap (m.h.discrete.trans (le_add m.h _ m.O.one) small)
  obtain ⟨a,ea⟩ := Budget.exact_pad m.h z 5
  have fits : m.O.le (m.O.mul (m.O.succ (cells p d)) (m.O.len (m.R.emb 16))) (m.O.len a) := by
    rw [width,ea,m.h.discrete.mul_comm]
    exact mul_l m.h _ small
  have start : (base m.D).sat (fun _ => m.O.zero) () := trivial
  apply Counted.withWord (m := m) start p
  intro Γ r e τ y hy hp
  have hz := Num.last m.O Γ
  have hn := (Num.emb m.h Γ.push (paths m d).length).mul (hp.size.lift Γ.ext)
  have hs := Num.emb m.h Γ.push 16
  have ne : m.R.emb 16 ≠ m.O.zero := by
    rw [← m.h.emb_zero]; exact fun h => (by decide : (16:Nat) ≠ 0) (m.R.inj h)
  obtain ⟨w,hw,t⟩ := Queue.index (K := fun _ => lengths m (slots p d))
    (L := fun _ => letters m (slots p d)) m.h (Ctx.assign hy z) hz hs hn hs
    (lengths_def (paths m d) (hp.lift Γ.ext)) (letters_def (paths m d) (hp.lift Γ.ext))
    raw small fits ne cap (m.h.discrete.refl _)
    (fun {_ _ _ _} _ _ v => m.h.len_mono (m.R.le_of_lt (alphabet v)))
  refine ⟨z,w,ez,?_,t⟩
  rw [← width]
  exact hw

theorem polynomial_tape (p : m.R.Word) (d : Nat) :
    ∃ z w : m.D, Tape p d z w ∧
      m.O.le w (FragModal.power m.R (m.R.addFn p.code (m.R.emb 2)) (2*(5*(copies d+16)))) := by
  obtain ⟨z,w,_,le,t⟩ := tape p d
  refine ⟨z,w,t,polynomial m.h _ _ (m.h.discrete.trans le ?_)⟩
  rw [m.h.discrete.mul_comm,← m.R.mul_emb,m.h.mul_eq,m.h.discrete.mul_assoc]
  exact mul_l m.h _ (bound p d).1

end
end SIT.Sharp.Slots
