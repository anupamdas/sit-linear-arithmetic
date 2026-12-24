import SIT.FragWordLineScale
import SIT.FragModalReplayDef

/-!
# The first pass over nonstandard words of a positive fragment
Each key is a literal subword of a printed formula. There is one
separate credit stream for each standard path. All operations are on
the original word type, using the weak stream laws.
-/
namespace SIT.FragTable
open Semantics FragBuss

structure Model where
  D : Type
  O : Ops D
  h : O.Models 1

namespace Model
abbrev M (m : Model) := m.O.graphs
noncomputable abbrev R (m : Model) := m.h.ring
theorem ind (m : Model) : FragWord.Weak m.M := m.h.ind.weak (Nat.le_refl _)
noncomputable abbrev stream (m : Model) := FragWord.stream m.R m.ind
end Model

noncomputable section
abbrev power (m : Model) := FragModal.power m.R
abbrev Path := List Bool

def paths : Nat → List Path
  | 0 => [[]]
  | d+1 => [] :: ((paths d).map (false :: ·) ++ (paths d).map (true :: ·))

@[simp] theorem mem_paths {d : Nat} {s : Path} : s ∈ paths d ↔ s.length ≤ d := by
  induction d generalizing s with
  | zero => simp [paths]
  | succ d ih =>
    cases s with
    | nil => simp [paths]
    | cons i s => cases i <;> simp [paths,ih]

/-- The extra numerical parameter bounds syntax certificates. -/
structure Tree where
  child : ∀ m : Model, m.D → Bool → m.R.Word → m.R.Word → Prop
  functional : ∀ {m t i a b c}, child m t i a b → child m t i a c → b = c
  shorter : ∀ {m t i a b}, child m t i a b → m.R.LT b.scale a.scale
  inside : ∀ {m t i a b}, child m t i a b → ∃ u v : m.R.Word,
    a = m.stream.cat (m.stream.cat u b) v

namespace Tree
variable (T : Tree) (m : Model) (t : m.D)

def reach : Path → m.R.Word → m.R.Word → Prop
  | [], a, b => a = b
  | i :: s, a, b => ∃ u, T.child m t i a u ∧ reach s u b

def slot (p : m.R.Word) (s : Path) (r b : m.R.Word) : Prop :=
  ∃ a, (m.stream).segment p r a ∧ T.reach m t s a b

def hits (p : m.R.Word) (s : Path) (b : m.R.Word) : Prop :=
  ∃ r, T.slot m t p s r b

def marked (p : m.R.Word) (d : Nat) (b : m.R.Word) : Prop :=
  ∃ s ∈ paths d, T.hits m t p s b

variable {T m t} {a b c p r : m.R.Word} {s : Path} {i : Bool} {d : Nat}

theorem reach_unique (h : T.reach m t s a b) (h' : T.reach m t s a c) : b = c := by
  induction s generalizing a with
  | nil => exact Eq.trans (Eq.symm h) h'
  | cons i s ih =>
    obtain ⟨x,hx,hb⟩ := h
    obtain ⟨y,hy,hc⟩ := h'
    cases T.functional hx hy
    exact ih hb hc

theorem reach_le (h : T.reach m t s a b) : m.M.le b.scale a.scale := by
  induction s generalizing a with
  | nil =>
    cases (show a = b from h)
    exact m.R.refl _
  | cons i s ih =>
    obtain ⟨_,hx,hb⟩ := h
    exact m.R.trans (ih hb) (m.R.le_of_lt (T.shorter hx))

theorem reach_child (h : T.reach m t s a b) (h' : T.child m t i b c) :
    T.reach m t (s ++ [i]) a c := by
  induction s generalizing a with
  | nil =>
    cases (show a = b from h)
    exact ⟨c,h',rfl⟩
  | cons j s ih =>
    obtain ⟨x,hx,hb⟩ := h
    exact ⟨x,hx,ih hb⟩

theorem prefix_bound (h : T.slot m t p s r b) : m.M.le r.scale p.scale := by
  obtain ⟨a,hr,_⟩ := h
  exact (FragWord.segment_scale m.ind hr).1

theorem slot_bound (h : T.slot m t p s r b) : m.M.le b.scale p.scale := by
  obtain ⟨a,hr,hb⟩ := h
  exact m.R.trans (reach_le hb) (FragWord.member_scale m.ind ⟨r,hr⟩)

theorem marked_bound (h : T.marked m t p d b) : m.M.le b.scale p.scale := by
  obtain ⟨_,_,_,he⟩ := h
  exact slot_bound he

theorem marked_root (T : Tree) (t : m.D) (d : Nat) (h : (m.stream).member p a) :
    T.marked m t p d a := by
  obtain ⟨r,hr⟩ := h
  exact ⟨[],mem_paths.mpr (Nat.zero_le _),r,a,hr,rfl⟩

theorem marked_mono {e : Nat} (h : T.marked m t p d b) (hd : d ≤ e) :
    T.marked m t p e b := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,mem_paths.mpr (Nat.le_trans (mem_paths.mp hs) hd),he⟩

/-- Depth `d+1` supplies all the children of the marked words at depth
`d`, even if marking was triggered by a different occurrence. -/
theorem marked_child (h : T.marked m t p d b) (hc : T.child m t i b c) :
    T.marked m t p (d+1) c := by
  obtain ⟨s,hs,r,a,hr,hb⟩ := h
  exact ⟨s ++ [i],mem_paths.mpr (by simpa using Nat.succ_le_succ (mem_paths.mp hs)),
    r,a,hr,reach_child hb hc⟩

end Tree

variable {m : Model} {a b p w : m.R.Word} {t u v : m.D}

/-- One copy of the formula and one separator, measured by scale. -/
def weight (m : Model) (b : m.R.Word) : m.D := m.R.mulFn b.scale (m.R.emb 16)

theorem delete_line (h : (m.stream).member w a) :
    ∃ y : m.R.Word, m.R.mulFn (weight m a) y.scale = w.scale ∧
      ∀ b, b ≠ a → (m.stream).member w b → (m.stream).member y b := by
  let S := m.stream
  obtain ⟨r,hr,ha,z,rfl⟩ := h
  refine ⟨S.cat r z,?_,?_⟩
  · change m.R.mulFn (weight m a) (m.R.mulFn r.scale z.scale) =
      m.R.mulFn (m.R.mulFn (m.R.mulFn r.scale a.scale) (m.R.emb 16)) z.scale
    rw [← m.R.mul_assoc,m.R.mul_comm _ r.scale,weight,← m.R.mul_assoc]
  · intro b ne hb
    obtain ⟨q,hq⟩ := hb
    rw [S.assoc r a S.sep,S.assoc r] at hq
    rcases S.segment_split hr hq with h' | ⟨_,_,h'⟩
    · exact S.member_left ⟨q,h'⟩
    rcases S.segment_split (.inr ⟨a,rfl⟩) h' with he | ⟨_,_,he⟩
    · exact False.elim (ne (S.segment_single ha he).2)
    · exact S.member_right hr ⟨_,he⟩

theorem power_mono {x y : m.D} (le : m.M.le x y) (n : Nat) :
    m.M.le (power m x n) (power m y n) := FragModal.power_mono (R := m.R) le n

theorem power_one (m : Model) (n : Nat) : power m (m.R.emb 1) n = m.R.emb 1 :=
  FragModal.power_one m.R n

theorem power_mul_dist (m : Model) (u v : m.D) (n : Nat) :
    power m (m.R.mulFn u v) n = m.R.mulFn (power m u n) (power m v n) :=
  FragModal.power_mul_dist m.R u v n
theorem power_add (m : Model) (u : m.D) (i j : Nat) :
    power m u (i+j) = m.R.mulFn (power m u i) (power m u j) :=
  FragModal.power_add m.R u i j

theorem power_ge_one (h : m.M.le (m.R.emb 1) v) (n : Nat) :
    m.M.le (m.R.emb 1) (power m v n) := by
  have le := power_mono h n
  rw [power_one] at le
  exact le

theorem power_ge (h : m.M.le (m.R.emb 1) v) (n : Nat) : m.M.le v (power m v (n+1)) := by
  have le := m.R.mul_le_mul_right v (power_ge_one h n)
  rw [m.R.one_mul] at le
  exact le

theorem word_one (a : m.R.Word) : m.M.le (m.R.emb 1) a.scale := by
  have le := m.R.discrete ((m.R.pos_iff _).mpr a.scale_ne)
  rw [m.R.zero_add] at le
  exact le

namespace Tree
variable {T : Tree} {s : Path} {ss : List Path}

theorem delete_hit (h : T.hits m t w s b) :
    ∃ y : m.R.Word, m.M.le (m.R.mulFn (weight m b) y.scale) w.scale ∧
      ∀ c, c ≠ b → T.hits m t w s c → T.hits m t y s c := by
  obtain ⟨r,a,hr,hb⟩ := h
  obtain ⟨y,he,hy⟩ := delete_line (m := m) ⟨r,hr⟩
  refine ⟨y,?_,?_⟩
  · rw [← he]
    exact m.R.mul_le_mul_right _ (m.R.mul_le_mul_right _ (reach_le hb))
  · rintro c ne ⟨u,x,hu,hc⟩
    have hn : x ≠ a := by
      rintro rfl
      exact ne (reach_unique hc hb)
    obtain ⟨j,hj⟩ := hy x hn ⟨u,hu⟩
    exact ⟨j,x,hj,hc⟩

/-- `reserve` covers the pending predicate `Q` on words of scale at
most `p.scale`, using streams of joint cost at most `v`.
The coefficient for each word including its separator is `C+1`. -/
def reserve (T : Tree) (m : Model) (t : m.D) (p : m.R.Word) (C : Nat) :
    List Path → (m.R.Word → Prop) → m.D → Prop
  | [], Q, v => m.M.le (m.R.emb 1) v ∧ ∀ b, m.M.le b.scale p.scale → ¬ Q b
  | s :: ss, Q, v => ∃ w : m.R.Word, ∃ u, m.M.le (m.R.mulFn (power m w.scale (C+1)) u) v ∧
      reserve T m t p C ss (fun b => Q b ∧ ¬ T.hits m t w s b) u

variable {Q Q' : m.R.Word → Prop} {C : Nat}

theorem reserve_one (h : T.reserve m t p C ss Q v) : m.M.le (m.R.emb 1) v := by
  induction ss generalizing v Q with
  | nil => exact h.1
  | cons s ss ih =>
    obtain ⟨w,u,hu,h'⟩ := h
    have e := m.R.mul_le_mul (power_ge_one (word_one w) (C+1)) (ih h')
    rw [m.R.mul_one] at e
    exact m.R.trans e hu

theorem reserve_mono (h : T.reserve m t p C ss Q v)
    (le : ∀ b, Q' b → Q b) : T.reserve m t p C ss Q' v := by
  induction ss generalizing v Q Q' with
  | nil => exact ⟨h.1,fun b hb g => h.2 b hb (le b g)⟩
  | cons s ss ih =>
    obtain ⟨w,u,hu,h'⟩ := h
    exact ⟨w,u,hu,ih h' (fun b g => ⟨le b g.1,g.2⟩)⟩

theorem reserve_init (C : Nat) (h : ∀ b, Q b → ∃ s ∈ ss, T.hits m t p s b) :
    T.reserve m t p C ss Q (power m p.scale ((C+1) * ss.length)) := by
  induction ss generalizing Q with
  | nil =>
    refine ⟨m.R.refl _,?_⟩
    intro b _ hb
    exact (show False by simpa using h b hb)
  | cons s ss ih =>
    refine ⟨p,power m p.scale ((C+1)*ss.length),?_,ih ?_⟩
    · rw [List.length_cons,Nat.mul_succ,Nat.add_comm ((C+1)*ss.length),power_add m p.scale (C+1)]
      exact m.R.refl _
    · rintro b ⟨hb,hn⟩
      obtain ⟨i,hi,g⟩ := h b hb
      rcases List.mem_cons.mp hi with rfl | hi
      · exact False.elim (hn g)
      · exact ⟨i,hi,g⟩

theorem reserve_step (h : T.reserve m t p C ss Q v) (hb : Q b) (le : m.M.le b.scale p.scale)
    (sub : ∀ c, Q' c → Q c ∧ c ≠ b) :
    ∃ u, m.M.le (m.R.mulFn (power m (weight m b) (C+1)) u) v ∧
      T.reserve m t p C ss Q' u := by
  induction ss generalizing v Q Q' with
  | nil => exact False.elim (h.2 b le hb)
  | cons s ss ih =>
    obtain ⟨w,u,hu,h'⟩ := h
    by_cases e : T.hits m t w s b
    · obtain ⟨y,hy,keep⟩ := delete_hit e
      refine ⟨m.R.mulFn (power m y.scale (C+1)) u,?_,y,u,m.R.refl _,reserve_mono h' ?_⟩
      · rw [← m.R.mul_assoc,← power_mul_dist]
        exact m.R.trans (m.R.mul_le_mul_right _ (power_mono hy _)) hu
      · rintro c ⟨hc,no⟩
        obtain ⟨hc',ne⟩ := sub c hc
        exact ⟨hc',fun hit => no (keep c ne hit)⟩
    · obtain ⟨z,hz,g⟩ := ih (Q' := fun c => Q' c ∧ ¬ T.hits m t w s c) h' ⟨hb,e⟩
        (fun c hc => ⟨⟨(sub c hc.1).1,hc.2⟩,(sub c hc.1).2⟩)
      refine ⟨m.R.mulFn (power m w.scale (C+1)) z,?_,w,z,m.R.refl _,g⟩
      rw [← m.R.mul_assoc,m.R.mul_comm _ (power m w.scale _),m.R.mul_assoc]
      exact m.R.trans (m.R.mul_le_mul_left _ hz) hu

/-- Apply this separately to the description table and the output proof.
Independent copies of the credit witnesses are allowed. -/
def paid (T : Tree) (m : Model) (t : m.D) (p : m.R.Word) (C : Nat) (ss : List Path)
    (Q : m.R.Word → Prop) (obj : m.R.Word) (cap : m.D) : Prop :=
  ∃ v, m.M.le (m.R.mulFn obj.scale v) cap ∧ T.reserve m t p C ss Q v

variable {obj obj' : m.R.Word} {cap : m.D}

theorem paid_init (C d : Nat) (h : ∀ b, Q b → T.marked m t p d b) :
    T.paid m t p C (paths d) Q (m.stream).empty
      (power m p.scale ((C+1) * (paths d).length)) := by
  refine ⟨_,?_,reserve_init C h⟩
  exact (m.R.one_mul _).symm ▸ m.R.refl _

theorem paid_step (h : T.paid m t p C ss Q obj cap) (hb : Q b) (le : m.M.le b.scale p.scale)
    (sub : ∀ c, Q' c → Q c ∧ c ≠ b)
    (cost : m.M.le obj'.scale (m.R.mulFn obj.scale (power m (weight m b) (C+1)))) :
    T.paid m t p C ss Q' obj' cap := by
  obtain ⟨v,hv,g⟩ := h
  obtain ⟨u,hu,gu⟩ := reserve_step g hb le sub
  refine ⟨u,?_,gu⟩
  have h' := m.R.mul_le_mul_right u cost
  rw [m.R.mul_assoc] at h'
  exact m.R.trans h' (m.R.trans (m.R.mul_le_mul_left _ hu) hv)

theorem paid_bound (h : T.paid m t p C ss Q obj cap) : m.M.le obj.scale cap := by
  obtain ⟨v,hv,h'⟩ := h
  have le := m.R.mul_le_mul_left obj.scale (reserve_one h')
  rw [m.R.mul_one] at le
  exact m.R.trans le hv

end Tree
end
end SIT.FragTable
