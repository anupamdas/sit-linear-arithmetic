import SIT.ModelMark
import SIT.ScanSize

/-!
# Paying for distinct retained words in arbitrary models

Counting occupied bits is unnecessary. Keep one stream of unused printed
lines for each standard path. Initially every stream is a copy of the
proof. To pay for a word, delete one source line on one path. Since the
path is functional this preserves coverage of every other literal word.

A stream contributes its scale raised to a fixed positive standard
power. The decrease pays for a block whose length is at most that many
copies of the retained word with a separator. The argument uses word
splitting, order and multiplication in the model.
-/
namespace SIT.ModelMark
open Semantics RingOps Scan
open Param (Model)

variable {m : Model} {a b p w : m.R.Word} {t u v : m.D}

/-- One copy of the formula and one separator, measured by scale. -/
def weight (m : Model) (b : m.R.Word) : m.D := m.R.mulFn b.scale (m.R.emb 16)

theorem delete_line (h : (m.R.stream m.ind).member w a) :
    ∃ y : m.R.Word, m.R.mulFn (weight m a) y.scale = w.scale ∧
      ∀ b, b ≠ a → (m.R.stream m.ind).member w b → (m.R.stream m.ind).member y b := by
  let S := m.R.stream m.ind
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

theorem power_mul_dist (m : Model) (u v : m.D) (n : Nat) :
    power m (m.R.mulFn u v) n = m.R.mulFn (power m u n) (power m v n) := by
  induction n with
  | zero => exact (m.R.mul_one _).symm
  | succ n ih =>
    rw [power,ih,power,power,m.R.mul_assoc,← m.R.mul_assoc _ u,
      m.R.mul_comm _ u,m.R.mul_assoc u,m.R.mul_assoc]

theorem power_add (m : Model) (u : m.D) (i j : Nat) :
    power m u (i+j) = m.R.mulFn (power m u i) (power m u j) := by
  induction j with
  | zero => exact (m.R.mul_one _).symm
  | succ j ih => rw [Nat.add_succ,power,ih,m.R.mul_assoc,power]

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
    T.paid m t p C (paths d) Q (m.R.stream m.ind).empty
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
end SIT.ModelMark
