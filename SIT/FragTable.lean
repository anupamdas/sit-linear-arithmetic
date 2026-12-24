import SIT.FragTableMark

/-!
# Building certified rows in code order
The single stage induction is isolated here. Its first-level
definition and discharge in arbitrary models are proved separately.
-/
namespace SIT.FragTable
noncomputable section
open Semantics
section

/-- Local row tests may inspect the input and the strict prefix of
the table. The second test can also inspect the auxiliary output word. -/
structure Spec where
  row : ∀ m : Model, m.D → m.R.Word → m.R.Word → m.R.Word → m.R.Word → Prop
  aux : ∀ m : Model, m.D → m.R.Word → m.R.Word → m.R.Word → Prop
variable (T : Tree) (d : Nat) (F : Spec) (m : Model) (n : m.D) (p : m.R.Word)

def done (i : m.D) (a : m.R.Word) :=
  T.marked m n p (d+1) a ∧ m.R.LT a.code i

def State (i : m.D) (t q : m.R.Word) :=
  let S := m.stream
  S.checked (F.row m n p) t ∧
  (∀ r a b, S.row t r a b → done T d m n p i a) ∧
  (∀ a, done T d m n p i a → ∃ b, S.lookup t a b) ∧
  F.aux m n p t q

def stage (i : m.D) :=
  ∃ t : m.R.Word, m.M.le t.scale n ∧
  ∃ q : m.R.Word, m.M.le q.scale n ∧ State T d F m n p i t q

def Ready (a t : m.R.Word) :=
  T.marked m n p d a → ∀ j c, T.child m n j a c → ∃ b, (m.stream).lookup t c b

def Advance :=
  let S := m.stream
  ∀ a t q, T.marked m n p (d+1) a → State T d F m n p a.code t q →
    Ready T d m n p a t →
    ∃ b q', S.entry a ∧ S.entry b ∧ F.row m n p t a b ∧
      F.aux m n p (S.store t a b) q' ∧ m.M.le (S.store t a b).scale n ∧ m.M.le q'.scale n

variable {T d F m n p} {t q a : m.R.Word} {i : m.D}

theorem ready (h : State T d F m n p a.code t q) : Ready T d m n p a t := by
  intro ha j c hc
  exact h.2.2.1 c ⟨Tree.marked_child ha hc,FragWord.Word.code_lt_of_scale_lt m.ind (T.shorter hc)⟩

theorem fresh (h : State T d F m n p a.code t q) (b : m.R.Word) :
    ¬ (m.stream).lookup t a b := by
  rintro ⟨r,hr⟩
  exact (h.2.1 r a b hr).2 (m.R.refl _)

theorem start (T : Tree) (d : Nat) (hn : m.M.le (m.R.emb 1) n)
    (h : F.aux m n p (m.stream).empty (m.stream).empty) :
    stage T d F m n p (m.R.emb 0) := by
  let S := m.stream
  exact ⟨S.empty,hn,S.empty,hn,S.checked_empty,fun _ _ _ hr => (S.no_row_empty hr).elim,
    fun _ ha => (ha.2 (m.R.least _)).elim,h⟩

theorem next_iff :
    done T d m n p (m.R.addFn i (m.R.emb 1)) a ↔
      done T d m n p i a ∨ T.marked m n p (d+1) a ∧ a.code = i := by
  unfold done
  rw [m.R.lt_succ_iff,← and_or_left]
  exact and_congr Iff.rfl ⟨m.R.lt_or_eq_of_le,
    fun h => h.elim m.R.le_of_lt (fun he => he ▸ m.R.refl _)⟩

theorem step (advance : Advance T d F m n p) (h : stage T d F m n p i) :
    stage T d F m n p (m.R.addFn i (m.R.emb 1)) := by
  let S := m.stream
  obtain ⟨t,ht,q,hq,hstate⟩ := h
  by_cases existsKey : ∃ a, T.marked m n p (d+1) a ∧ a.code = i
  · obtain ⟨a,ha,rfl⟩ := existsKey
    obtain ⟨b,q',ea,eb,hr,aux,ht',hq'⟩ := advance a t q ha hstate (ready hstate)
    have hbr := hstate.1.1
    refine ⟨_,ht',_,hq',S.checked_store hstate.1 ea eb (fresh hstate) hr,?_,?_,aux⟩
    · intro r c e hce
      rw [next_iff]
      rcases (S.row_store_iff hbr ea eb).mp hce with hce | ⟨_,rfl,_⟩
      · exact Or.inl (hstate.2.1 _ _ _ hce)
      · exact Or.inr ⟨ha,rfl⟩
    · intro c hc
      rcases next_iff.mp hc with hc | ⟨_,he⟩
      · obtain ⟨e,hce⟩ := hstate.2.2.1 _ hc
        exact ⟨e,(S.lookup_store_iff hbr ea eb).mpr (Or.inl hce)⟩
      · exact ⟨b,(S.lookup_store_iff hbr ea eb).mpr (Or.inr ⟨FragWord.Word.code_inj m.ind he,rfl⟩)⟩
  · refine ⟨t,ht,q,hq,hstate.1,?_,?_,hstate.2.2.2⟩
    · exact fun r a b hr => next_iff.mpr (Or.inl (hstate.2.1 r a b hr))
    · intro a ha
      exact hstate.2.2.1 a ((next_iff.mp ha).resolve_right (fun e => existsKey ⟨a,e⟩))

def Induct (m : Model) (P : m.D → Prop) :=
  P (m.R.emb 0) → (∀ i, P i → P (m.R.addFn i (m.R.emb 1))) → ∀ i, P i

theorem construct (ind : Induct m (stage T d F m n p)) (hn : m.M.le (m.R.emb 1) n)
    (init : F.aux m n p (m.stream).empty (m.stream).empty)
    (advance : Advance T d F m n p) :
    let S := m.stream
    ∃ t : m.R.Word, m.M.le t.scale n ∧ ∃ q : m.R.Word, m.M.le q.scale n ∧
      S.checked (F.row m n p) t ∧ (∀ a, T.marked m n p (d+1) a ↔ ∃ b, S.lookup t a b) ∧
      F.aux m n p t q := by
  obtain ⟨t,ht,q,hq,hs⟩ := ind (start T d hn init)
    (fun _ => step advance) (m.R.addFn p.scale p.scale)
  refine ⟨t,ht,q,hq,hs.1,?_,hs.2.2.2⟩
  intro a
  constructor
  · intro ha
    have h := Tree.marked_bound ha
    exact hs.2.2.1 a ⟨ha,m.R.lt_of_lt_of_le a.code_lt_twice (m.R.add_le_add h h)⟩
  · rintro ⟨b,r,hr⟩
    exact (hs.2.1 _ _ _ hr).1

end

variable (T : Tree) (d C : Nat) (F : Spec) (m : Model) (n : m.D) (p t : m.R.Word)

def pending (a : m.R.Word) :=
  T.marked m n p (d+1) a ∧ ¬ ∃ b, (m.stream).lookup t a b

def credit (z : m.R.Word) :=
  T.paid m n p (C+2) (paths (d+1)) (pending T d m n p t) z n

def costed : Spec where
  row := F.row
  aux m n p t q := F.aux m n p t q ∧ credit T d C m n p t t ∧ credit T d C m n p t q

def degree := (C + 3) * (paths (d + 1)).length
def cap := power m p.scale (degree d C)

/-- The input cap can be any larger element, for example a common
polynomial bound for syntax certificates and both outputs. -/
theorem credit_init (h : m.M.le (cap d C m p) n) :
    let S := m.stream
    credit T d C m n p S.empty S.empty := by
  have hi := Tree.paid_init (T := T) (m := m) (t := n) (p := p)
    (Q := pending T d m n p (m.stream).empty) (C+2) (d+1) (fun _ e => e.1)
  obtain ⟨v,hv,tr⟩ := hi
  exact ⟨v,m.R.trans hv h,tr⟩

/-- Growth in the value field, plus the key and three separators. -/
theorem store_cost {a b : m.R.Word} (hb : m.M.le b.scale (power m (weight m a) C)) :
    m.M.le ((m.stream).store t a b).scale
      (m.R.mulFn t.scale (power m (weight m a) (C+3))) := by
  have h16 : m.M.le (m.R.emb 16) (weight m a) := by
    have h := m.R.mul_le_mul_right (m.R.emb 16) (word_one a)
    rw [m.R.one_mul] at h
    exact h
  let mul := m.R.mulFn
  let s := m.R.emb 16
  change m.M.le (mul (mul (mul (mul (mul (mul t.scale (m.R.emb 1)) s) a.scale) s)
    b.scale) s) _
  unfold mul
  rw [m.R.mul_one,m.R.mul_assoc _ a.scale s]
  change m.M.le (m.R.mulFn (m.R.mulFn (m.R.mulFn (m.R.mulFn t.scale s)
    (weight m a)) b.scale) s) _
  rw [m.R.mul_assoc t.scale, m.R.mul_assoc t.scale, m.R.mul_assoc t.scale]
  apply m.R.mul_le_mul_left
  rw [m.R.mul_comm (m.R.mulFn s (weight m a)) b.scale,← m.R.mul_assoc b.scale]
  exact m.R.mul_le_mul (m.R.mul_le_mul_right _ (m.R.mul_le_mul hb h16)) h16

/-- The single-key extension condition. Only local growth of the new
description and output block is required. -/
def LocalStep :=
  let S := m.stream
  ∀ a t q, T.marked m n p (d+1) a → State T d F m n p a.code t q →
    Ready T d m n p a t →
    ∃ b q', S.entry a ∧ S.entry b ∧ F.row m n p t a b ∧
      F.aux m n p (S.store t a b) q' ∧
      m.M.le b.scale (power m (weight m a) C) ∧
      m.M.le q'.scale (m.R.mulFn q.scale (power m (weight m a) (C+3)))

variable {T d C F m n p t}

theorem advance_costed (localStep : LocalStep T d C F m n p) :
    Advance T d (costed T d C F) m n p := by
  let S := m.stream
  intro a t q ha hs ready
  have plain : State T d F m n p a.code t q :=
    ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1⟩
  obtain ⟨b,q',ea,eb,hr,aux,hb,hq⟩ := localStep a t q ha plain ready
  have pn : pending T d m n p t a :=
    ⟨ha,fun ⟨u,hu⟩ => fresh plain u hu⟩
  have sub (c : m.R.Word) (hc : pending T d m n p (S.store t a b) c) :
      pending T d m n p t c ∧ c ≠ a := by
    refine ⟨⟨hc.1,?_⟩,?_⟩
    · rintro ⟨u,hu⟩
      exact hc.2 ⟨u,(S.lookup_store_iff hs.1.1 ea eb).mpr (Or.inl hu)⟩
    · intro he
      exact hc.2 ⟨b,(S.lookup_store_iff hs.1.1 ea eb).mpr (Or.inr ⟨he,rfl⟩)⟩
  have h := Tree.marked_bound ha
  have pt : credit T d C m n p (S.store t a b) (S.store t a b) :=
    Tree.paid_step hs.2.2.2.2.1 pn h sub (store_cost C m t hb)
  have pq : credit T d C m n p (S.store t a b) q' :=
    Tree.paid_step hs.2.2.2.2.2 pn h sub hq
  exact ⟨b,q',ea,eb,hr,⟨aux,pt,pq⟩,Tree.paid_bound pt,Tree.paid_bound pq⟩

/-- The whole bounded pass follows from local tests and a single
marked-key extension, even for nonstandard proofs. -/
theorem build_bounded (ind : Induct m (stage T d (costed T d C F) m n p)) (budget : m.M.le (cap d C m p) n)
    (init : F.aux m n p (m.stream).empty (m.stream).empty)
    (localStep : LocalStep T d C F m n p) :
    let S := m.stream
    ∃ t : m.R.Word, m.M.le t.scale n ∧ ∃ q : m.R.Word, m.M.le q.scale n ∧
      S.checked (F.row m n p) t ∧ (∀ a, T.marked m n p (d+1) a ↔ ∃ b, S.lookup t a b) ∧
      F.aux m n p t q := by
  have hn := m.R.trans (power_ge_one (word_one p) (degree d C)) budget
  have hi := credit_init T d C m n p budget
  obtain ⟨t,ht,q,hq,hr,keys,aux,_,_⟩ :=
    construct (F := costed T d C F) ind hn ⟨init,hi,hi⟩ (advance_costed localStep)
  exact ⟨t,ht,q,hq,hr,keys,aux⟩

end
end SIT.FragTable
