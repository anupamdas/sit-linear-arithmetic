import SIT.ModelTable
import SIT.CreditsDef

/-!
# Internal construction of a table with a polynomial storage cap

Reserve one input stream for each path through a fixed number of
constructor positions. Spend from this reserve for each new entry
and separately for the corresponding block of output. The local
premise is the cost of producing one value and extending the output
at one key. It contains no global length or counting assumption.
-/

namespace SIT.ModelTable
open Semantics RingOps UniformB ModelMark
open Param (Model Ctx WFun Fun)
open Scan (power)

variable (T : Tree) (d C : Nat) (F : Spec) (m : Model) (n : m.D) (p t : m.R.Word)

def pending (a : m.R.Word) :=
  T.marked m n p (d+1) a ∧ ¬ ∃ b, (m.R.stream m.ind).lookup t a b

def credit (z : m.R.Word) :=
  T.paid m n p (C+2) (paths (d+1)) (pending T d m n p t) z n

theorem pending_def {Γ : Ctx} {cap : Fun Γ} {src tbl : WFun Γ}
    (k : Constants Γ) (hn : Num Γ cap) (hp : WNum Γ src) (ht : WNum Γ tbl) :
    Pending Γ (fun m x => pending T d m (cap m x) (src m x) (tbl m x)) := by
  intro Δ ρ f a ha
  refine (T.marked_def (d+1) (k.lift f) (hn.lift f) (hp.lift f) ha).and (Pred.neg ?_)
  refine Pred.congr (p := fun m x => ∃ b : m.R.Word, m.M.le b.scale (tbl m (ρ m x)).scale ∧
    (m.R.stream m.ind).lookup (tbl m (ρ m x)) (a m x) b) ?_ ?_
  · apply Pred.exWord (k.lift f) (ht.scale.lift f)
    intro Θ σ g b hb
    exact (ht.lift (f.comp g)).lookup (ha.lift g) hb (k.lift (f.comp g))
  · intro m x
    constructor
    · exact fun ⟨b,_,h⟩ => ⟨b,h⟩
    · rintro ⟨b,r,h⟩
      exact ⟨b,(Word.row_bounds m.ind h).2.2,r,h⟩

def costed : Spec where
  row := F.row
  row_def := F.row_def
  aux m n p t q := F.aux m n p t q ∧ credit T d C m n p t t ∧ credit T d C m n p t q
  aux_def := by
    intro Γ cap src tbl out k hn hp ht hq
    have pd : Pending Γ (fun m x => pending T d m (cap m x) (src m x) (tbl m x)) := by
      intro Δ ρ f a ha
      exact pending_def T d k hn hp ht f ha
    exact (F.aux_def k hn hp ht hq).and
      ((T.paid_def (C+2) (paths (d+1)) k hn hp pd ht hn).and
        (T.paid_def (C+2) (paths (d+1)) k hn hp pd hq hn))

def degree := (C + 3) * (paths (d + 1)).length
def cap := power m p.scale (degree d C)

/-- The input cap can be any larger element, for example a common
polynomial bound for syntax certificates and both outputs. -/
theorem credit_init (h : m.M.le (cap d C m p) n) :
    let S := m.R.stream m.ind
    credit T d C m n p S.empty S.empty := by
  have hi := Tree.paid_init (T := T) (m := m) (t := n) (p := p)
    (Q := pending T d m n p (m.R.stream m.ind).empty) (C+2) (d+1) (fun _ e => e.1)
  obtain ⟨v,hv,tr⟩ := hi
  exact ⟨v,m.R.trans hv h,tr⟩

/-- Growth in the value field, plus the key and three separators. -/
theorem store_cost {a b : m.R.Word} (hb : m.M.le b.scale (power m (ModelMark.weight m a) C)) :
    m.M.le ((m.R.stream m.ind).store t a b).scale
      (m.R.mulFn t.scale (power m (ModelMark.weight m a) (C+3))) := by
  have h16 : m.M.le (m.R.emb 16) (ModelMark.weight m a) := by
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
    (ModelMark.weight m a)) b.scale) s) _
  rw [m.R.mul_assoc t.scale, m.R.mul_assoc t.scale, m.R.mul_assoc t.scale]
  apply m.R.mul_le_mul_left
  rw [m.R.mul_comm (m.R.mulFn s (ModelMark.weight m a)) b.scale,← m.R.mul_assoc b.scale]
  exact m.R.mul_le_mul (m.R.mul_le_mul_right _ (m.R.mul_le_mul hb h16)) h16

/-- The single-key extension condition. Only local growth of the new
description and output block is required. -/
def LocalStep :=
  let S := m.R.stream m.ind
  ∀ a t q, T.marked m n p (d+1) a → State T d F m n p a.code t q →
    Ready T d m n p a t →
    ∃ b q', S.entry a ∧ S.entry b ∧ F.row m n p t a b ∧
      F.aux m n p (S.store t a b) q' ∧
      m.M.le b.scale (power m (ModelMark.weight m a) C) ∧
      m.M.le q'.scale (m.R.mulFn q.scale (power m (ModelMark.weight m a) (C+3)))

variable {T d C F m n p t}

theorem advance_costed (localStep : LocalStep T d C F m n p) :
    Advance T d (costed T d C F) m n p := by
  let S := m.R.stream m.ind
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
theorem build_bounded (budget : m.M.le (cap d C m p) n)
    (init : F.aux m n p (m.R.stream m.ind).empty (m.R.stream m.ind).empty)
    (localStep : LocalStep T d C F m n p) :
    let S := m.R.stream m.ind
    ∃ t : m.R.Word, m.M.le t.scale n ∧ ∃ q : m.R.Word, m.M.le q.scale n ∧
      S.checked (F.row m n p) t ∧ (∀ a, T.marked m n p (d+1) a ↔ ∃ b, S.lookup t a b) ∧
      F.aux m n p t q := by
  have hn := m.R.trans (power_ge_one (word_one p) (degree d C)) budget
  have hi := credit_init T d C m n p budget
  obtain ⟨t,ht,q,hq,hr,keys,aux,_,_⟩ :=
    construct (F := costed T d C F) hn ⟨init,hi,hi⟩ (advance_costed localStep)
  exact ⟨t,ht,q,hq,hr,keys,aux⟩

end SIT.ModelTable
