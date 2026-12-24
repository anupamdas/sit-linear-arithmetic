import SIT.FragCalcNamePrint
import SIT.FragPosName

/-!
# A trace for printing binary descriptions of unary names

A row contains one unary name and its raw body. Except at zero, the row
refers to a strictly earlier row, whose key has at most two thirds the
scale exponent of the new key. The geometric bound pays for the whole
trace. The trace and all rows are ordinary words in the model.
-/
namespace SIT.FragName.Templates
open Semantics RingOps FragModal FragModal.Model FragModal.Replay
open FragCheck.Pattern FragCalc.Stable Words
variable {T : Theory} {m : Model T} {g : Syntax m} (hp : T.Positive)
    {v w x y t r : m.R.Word} {W : List Nat}

def width (W : List Nat) :=
  (word initialBody).length + (part W false).length + (part W true).length

def budget (W : List Nat) := 3 * width W

def storage (W : List Nat) := 3 * (4 + budget W)

def Follows (W : List Nat) (r v x : m.R.Word) :=
  ∃ a b, (m.stream hp).lookup r a b ∧ ∃ d,
    Word.digitName d a v ∧ x = nextBody hp W d b

def Row (g : Syntax m) (W : List Nat) (r v x : m.R.Word) :=
  v.isName ∧ g.form x ∧ m.M.le x.scale (power m.R v.scale (budget W)) ∧
    ((v = m.R.word [.v] ∧ x = m.R.word (word initialBody)) ∨
      (v ≠ m.R.word [.v] ∧ Follows hp W r v x))

def Trace (g : Syntax m) (W : List Nat) (t : m.R.Word) :=
  (m.stream hp).checked (Row hp g W) t

def Built (g : Syntax m) (W : List Nat) (v : m.R.Word) :=
  ∃ t : m.R.Word, m.M.le t.scale (power m.R v.scale (storage W)) ∧ Trace hp g W t ∧
    (∀ r a b, (m.stream hp).row t r a b → m.M.le a.scale v.scale) ∧
    ∃ b, (m.stream hp).lookup t v b

variable {hp}

theorem lookup_prefix (h : (m.stream hp).row t r v x) (k : (m.stream hp).lookup r w y) :
    (m.stream hp).lookup t w y := by
  let S := m.stream hp
  obtain ⟨p,hp'⟩ := k
  refine ⟨p,?_⟩
  obtain ⟨u,e⟩ := h.2.2.2.2.2
  rw [e]
  repeat apply S.row_left
  exact hp'

theorem Trace.out (h : Trace hp g W t) (k : (m.stream hp).lookup t v x) :
    v.isName ∧ Ok hp g x ∧ m.M.le x.scale (power m.R v.scale (budget W)) ∧
    ((v = m.R.word [.v] ∧ x = m.R.word (word initialBody)) ∨
      (v ≠ m.R.word [.v] ∧ Follows hp W t v x)) := by
  obtain ⟨r,hr⟩ := k
  obtain ⟨hv,hx,le,step⟩ := h.2.2 _ _ _ hr
  refine ⟨hv,⟨hx,hr.2.2.1.1⟩,le,step.imp_right ?_⟩
  rintro ⟨ne,a,b,hl,e⟩
  exact ⟨ne,a,b,lookup_prefix hr hl,e⟩

theorem Trace.first (h : Trace hp g W t) (k : (m.stream hp).lookup t (m.R.word [.v]) x) :
    x = m.R.word (word initialBody) :=
  ((h.out k).2.2.2.resolve_right fun b => b.1 rfl).2

theorem Trace.parent (h : Trace hp g W t) (k : (m.stream hp).lookup t v x)
    (ne : v ≠ m.R.word [.v]) :
    ∃ a b, (m.stream hp).lookup t a b ∧ ∃ d,
      Word.digitName d a v ∧ x = nextBody hp W d b :=
  ((h.out k).2.2.2.resolve_left fun b => ne b.1).2

theorem entry_of_scale {w : m.R.Word} (h : (m.stream hp).clean w)
    (hw : m.M.le (m.R.emb 16) w.scale) : (m.stream hp).entry w := by
  refine ⟨h,?_⟩
  rintro rfl
  exact absurd ((m.R.le 16 1).mp hw) (by decide)

theorem name_entry (h : v.isName) : (m.stream hp).entry v :=
  entry_of_scale (FragWord.Word.isName.clean (m.weak hp) h) h.scale_bound

theorem initial_entry (m : Model T) :
    (m.stream hp).entry (m.R.word (word initialBody)) := by
  apply entry_of_scale (FragWord.word_clean m.R (m.weak hp) _)
  rw [m.R.word_scale,m.R.le,Header.scale]
  have len (A : Fm) : 1 ≤ (Words.word A).length := by
    cases A with
    | hole i => cases i
    | atom a => cases a <;> simp [Words.word,atomWord]
    | _ => simp [Words.word]
  exact Nat.le_trans (show 16 ≤ 16^1 by decide)
    (Nat.pow_le_pow_right (by decide) (len initialBody))

theorem next_entry (c : Closed hp g) (h : Ok hp g x) (W : List Nat) (d : Bool) :
    (m.stream hp).entry (nextBody hp W d x) := by
  apply entry_of_scale (h.next c W d).2
  rw [nextBody_eq]
  refine m.R.trans ?_ (FragWord.Word.left_le_cat_scale _ _ _)
  rw [m.R.word_scale,m.R.le,Header.scale]
  exact Nat.le_trans (show 16 ≤ 16^1 by decide)
    (Nat.pow_le_pow_right (by decide) (by simp [part]))

include hp in
theorem shrink {d : Bool} (hd : Word.digitName d v w)
    (ne : w ≠ m.R.word [.v]) (k : Nat) :
    m.M.le (power m.R v.scale (3*k)) (power m.R w.scale (2*k)) := by
  have h := power_mono (R := m.R) (digit_shrink hp hd ne) k
  rw [compound,compound] at h
  exact h

theorem next_bound {d : Bool} (hd : Word.digitName d v w) (ne : w ≠ m.R.word [.v])
    (h : m.M.le x.scale (power m.R v.scale (budget W))) :
    m.M.le (nextBody hp W d x).scale (power m.R w.scale (budget W)) := by
  have len : (part W d).length ≤ width W := by cases d <;> unfold width <;> omega
  have le := m.R.trans (lit_bound hd.2.1.scale_bound (part W d)) (power_le_power w len)
  rw [nextBody_eq,show budget W = width W + 2 * width W by unfold budget;omega,power_add]
  exact m.R.mul_le_mul le (m.R.trans h (shrink (hp := hp) hd ne (width W)))

theorem store_bound (hv : v.isName) (h : m.M.le x.scale (power m.R v.scale (budget W))) :
    m.M.le ((m.stream hp).store t v x).scale
      (m.R.mulFn t.scale (power m.R v.scale (4 + budget W))) := by
  let s := m.R.emb 16
  let mul := m.R.mulFn
  change m.M.le (mul (mul (mul (mul (mul (mul t.scale (m.R.emb 1)) s) v.scale) s)
    x.scale) s) _
  unfold mul
  rw [m.R.mul_one,m.R.mul_assoc t.scale,m.R.mul_assoc t.scale,m.R.mul_assoc t.scale,
    m.R.mul_assoc t.scale,power_add,m.R.mul_assoc _ x.scale s,m.R.mul_comm x.scale s,
    ← m.R.mul_assoc _ s x.scale]
  apply m.R.mul_le_mul_left
  apply m.R.mul_le_mul _ h
  have hs := hv.scale_bound
  simp only [power,m.R.one_mul]
  exact m.R.mul_le_mul (m.R.mul_le_mul (m.R.mul_le_mul hs (m.R.refl _)) hs) hs

theorem built_start (c : Closed hp g) (W : List Nat) :
    Built hp g W (m.R.word [.v]) := by
  let S := m.stream hp
  let a := m.R.word [.v]
  let b := m.R.word (word initialBody)
  have hv : a.isName := FragWord.Word.var_name (m.weak hp) m.R 0
  have ha := name_entry (hp := hp) hv
  have hb := initial_entry (hp := hp) m
  have bound : m.M.le b.scale (power m.R a.scale (budget W)) :=
    m.R.trans (lit_bound hv.scale_bound _) (power_le_power a (by unfold budget width;omega))
  have hr : Row hp g W S.empty a b := ⟨hv,(ok_word (hp := hp) c _).1,bound,Or.inl ⟨rfl,rfl⟩⟩
  refine ⟨S.store S.empty a b,?_,S.checked_store S.checked_empty ha hb
    (fun _ => S.no_lookup_empty) hr,?_,b,(S.lookup_store_iff (Or.inl rfl) ha hb).mpr
      (Or.inr ⟨rfl,rfl⟩)⟩
  · refine m.R.trans (store_bound hv bound) ?_
    change m.M.le (m.R.mulFn (m.R.emb 1) _) _
    rw [m.R.one_mul]
    exact power_le_power a (by unfold storage;omega)
  · intro r v x e
    rcases (S.row_store_iff (Or.inl rfl) ha hb).mp e with h|⟨_,rfl,_⟩
    · exact (S.no_row_empty h).elim
    · exact m.R.refl _

include hp in
theorem pay_step {d : Bool} (hd : Word.digitName d v w) (ne : w ≠ m.R.word [.v])
    (k : Nat) (ht : m.M.le t.scale (power m.R v.scale (3*k))) :
    m.M.le (m.R.mulFn t.scale (power m.R w.scale k)) (power m.R w.scale (3*k)) := by
  rw [show 3*k = 2*k + k by omega,power_add]
  exact m.R.mul_le_mul_right _ (m.R.trans ht (shrink (hp := hp) hd ne k))

theorem built_step (c : Closed hp g) {d : Bool} (hd : Word.digitName d v w)
    (ne : w ≠ m.R.word [.v]) (old : Built hp g W v) : Built hp g W w := by
  let S := m.stream hp
  obtain ⟨t,ht,trace,sm,x,lookup⟩ := old
  obtain ⟨_,hx,lx,_⟩ := trace.out lookup
  let y := nextBody hp W d x
  have hw := name_entry (hp := hp) hd.2.1
  have hy := next_entry c hx W d
  have le := next_bound (hp := hp) hd ne lx
  have hr : Row hp g W t w y :=
    ⟨hd.2.1,(hx.next c W d).1,le,Or.inr ⟨ne,v,x,lookup,d,hd,rfl⟩⟩
  have lt := parent_scale hp hd ne
  have fresh : ∀ b, ¬S.lookup t w b := fun _ ⟨r,h⟩ => lt (sm r _ _ h)
  refine ⟨S.store t w y,?_,S.checked_store trace hw hy fresh hr,?_,y,
    (S.lookup_store_iff trace.1 hw hy).mpr (Or.inr ⟨rfl,rfl⟩)⟩
  · refine m.R.trans (store_bound hd.2.1 le) ?_
    exact pay_step (hp := hp) hd ne (4 + budget W) ht
  · intro r a b e
    rcases (S.row_store_iff trace.1 hw hy).mp e with h|⟨_,rfl,_⟩
    · exact m.R.trans (sm _ _ _ h) (m.R.le_of_lt lt)
    · exact m.R.refl _

end SIT.FragName.Templates
