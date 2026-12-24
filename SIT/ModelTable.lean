import SIT.UniformRows
import SIT.ModelMark

/-!
# An internal first pass in code order

The stage index runs over ordinary numerical codes. The partial table
contains exactly the marked keys (at depth d+1) strictly below the
index. Word code orders shorter words before longer ones, so each child
needed at a marked key is already present. Equal-length keys are
ordered by payload, with no tie-breaking information stored in the
table. A second bounded word is available for an output proof.

The construction uses the model's bounded induction axiom. It is
parametric in a local row test and a resource and certificate relation.
The local extension and budget hypotheses are explicit.
-/

namespace SIT.ModelTable
open Semantics RingOps UniformB
open Param (Model Ctx WFun Fun)
open ModelMark (Tree)

/-- Local row tests may inspect the input and the strict prefix of
the table. The second test can also inspect the auxiliary output word. -/
structure Spec where
  row : ∀ m : Model, m.D → m.R.Word → m.R.Word → m.R.Word → m.R.Word → Prop
  aux : ∀ m : Model, m.D → m.R.Word → m.R.Word → m.R.Word → Prop
  row_def : ∀ {Γ : Ctx} {n : Fun Γ} {p r a b : WFun Γ}, Constants Γ → Num Γ n →
    WNum Γ p → WNum Γ r → WNum Γ a → WNum Γ b →
    Pred Γ (fun m x => row m (n m x) (p m x) (r m x) (a m x) (b m x))
  aux_def : ∀ {Γ : Ctx} {n : Fun Γ} {p t q : WFun Γ}, Constants Γ → Num Γ n →
    WNum Γ p → WNum Γ t → WNum Γ q →
    Pred Γ (fun m x => aux m (n m x) (p m x) (t m x) (q m x))

variable (T : Tree) (d : Nat) (F : Spec) (m : Model) (n : m.D) (p : m.R.Word)

def done (i : m.D) (a : m.R.Word) :=
  T.marked m n p (d+1) a ∧ m.R.LT a.code i

def State (i : m.D) (t q : m.R.Word) :=
  let S := m.R.stream m.ind
  S.checked (F.row m n p) t ∧
  (∀ r a b, S.row t r a b → done T d m n p i a) ∧
  (∀ a, done T d m n p i a → ∃ b, S.lookup t a b) ∧
  F.aux m n p t q

def stage (i : m.D) :=
  ∃ t : m.R.Word, m.M.le t.scale n ∧
  ∃ q : m.R.Word, m.M.le q.scale n ∧ State T d F m n p i t q

section Definability

variable {Γ : Ctx} {cap ix : Fun Γ} {src tbl out a : WFun Γ}

theorem before_def (ha : WNum Γ a) (hi : Num Γ ix) :
    Pred Γ (fun m x => m.R.LT (a m x).code (ix m x)) := by
  refine Pred.congr (p := fun m x => ∃ j, m.M.le j (ix m x) ∧
    (a m x).code = j ∧ m.R.LT j (ix m x)) ?_ ?_
  · apply Pred.bex hi
    intro Δ ρ e j hj
    exact ((ha.raw.lift e).add (ha.scale.lift e) hj).and (hj.lt (hi.lift e))
  · intro m x
    exact ⟨fun ⟨_,_,h,hj⟩ => h.symm ▸ hj,fun h => ⟨_,m.R.le_of_lt h,rfl,h⟩⟩

theorem done_def (k : Constants Γ) (hn : Num Γ cap) (hp : WNum Γ src)
    (hi : Num Γ ix) (ha : WNum Γ a) :
    Pred Γ (fun m x => done T d m (cap m x) (src m x) (ix m x) (a m x)) :=
  (T.marked_def (d+1) k hn hp ha).and (before_def ha hi)

theorem complete_def (k : Constants Γ) (hn : Num Γ cap) (hp : WNum Γ src)
    (hi : Num Γ ix) (ht : WNum Γ tbl) :
    Pred Γ (fun m x => ∀ a, done T d m (cap m x) (src m x) (ix m x) a →
      ∃ b, (m.R.stream m.ind).lookup (tbl m x) a b) := by
  refine Pred.congr (p := fun m x => ∀ a : m.R.Word, m.M.le a.scale (src m x).scale →
    done T d m (cap m x) (src m x) (ix m x) a →
    ∃ b : m.R.Word, m.M.le b.scale (tbl m x).scale ∧
      (m.R.stream m.ind).lookup (tbl m x) a b) ?_ ?_
  · apply Pred.allWord k hp.scale
    intro Δ ρ e a ha
    refine (done_def T d (k.lift e) (hn.lift e) (hp.lift e) (hi.lift e) ha).imp ?_
    apply Pred.exWord (k.lift e) (ht.scale.lift e)
    intro Θ σ f b hb
    exact (ht.lift (e.comp f)).lookup (ha.lift f) hb (k.lift (e.comp f))
  · intro m x
    constructor
    · intro h a ha
      obtain ⟨b,_,hb⟩ := h a (Tree.marked_bound ha.1) ha
      exact ⟨b,hb⟩
    · intro h a _ ha
      obtain ⟨b,r,hr⟩ := h a ha
      exact ⟨b,(Word.row_bounds m.ind hr).2.2,r,hr⟩

theorem state_def (k : Constants Γ) (hn : Num Γ cap) (hp : WNum Γ src)
    (hi : Num Γ ix) (ht : WNum Γ tbl) (hq : WNum Γ out) :
    Pred Γ (fun m x => State T d F m (cap m x) (src m x) (ix m x) (tbl m x) (out m x)) := by
  unfold State
  refine Pred.and ?_ (Pred.and ?_ ((complete_def T d k hn hp hi ht).and
    (F.aux_def k hn hp ht hq)))
  · apply ht.checked k
    intro Δ ρ e r a b hr ha hb
    exact F.row_def (k.lift e) (hn.lift e) (hp.lift e) hr ha hb
  · apply ht.allRows k
    intro Δ ρ e r a b hr ha hb
    exact done_def T d (k.lift e) (hn.lift e) (hp.lift e) (hi.lift e) ha

theorem stage_def (k : Constants Γ) (hn : Num Γ cap) (hp : WNum Γ src)
    (hi : Num Γ ix) :
    Pred Γ (fun m x => stage T d F m (cap m x) (src m x) (ix m x)) := by
  apply Pred.exWord2 k hn
  intro Δ ρ e t q ht hq
  exact state_def T d F (k.lift e) (hn.lift e) (hp.lift e) (hi.lift e) ht hq

end Definability

/-- Only 0 is varied in the induction. The parameter at 10 is a
common numerical cap, and 8 and 9 hold the input word. -/
def parameters : Val m.D
  | 2 => m.R.emb 0
  | 3 => m.R.emb 1
  | 4 => m.R.emb 2
  | 5 => m.R.emb 15
  | 6 => m.R.emb 16
  | 7 => m.R.emb 13
  | 8 => p.scale
  | 9 => p.raw
  | 10 => n
  | _ => m.R.emb 0

def inputCtx : Ctx where
  X m := m.D × m.R.Word × m.D
  names := List.range 11
  sat m σ x := ∀ i ∈ List.range 11, σ i = set (parameters m x.1 x.2.1) 0 x.2.2 i
  localize h e := fun i hi => (e i hi).trans (h i hi)

theorem stage_input : Pred inputCtx (fun m x => stage T d F m x.1 x.2.1 x.2.2) := by
  have k : Constants inputCtx :=
    ⟨⟨2,by decide,by decide,fun _ _ _ h => h 2 (by decide)⟩,
     ⟨3,by decide,by decide,fun _ _ _ h => h 3 (by decide)⟩,
     ⟨4,by decide,by decide,fun _ _ _ h => h 4 (by decide)⟩,
     ⟨5,by decide,by decide,fun _ _ _ h => h 5 (by decide)⟩,
     ⟨6,by decide,by decide,fun _ _ _ h => h 6 (by decide)⟩,
     ⟨7,by decide,by decide,fun _ _ _ h => h 7 (by decide)⟩⟩
  apply stage_def T d F k
  · exact ⟨10,by decide,by decide,fun _ _ _ h => h 10 (by decide)⟩
  · exact ⟨⟨8,by decide,by decide,fun _ _ _ h => h 8 (by decide)⟩,
           ⟨9,by decide,by decide,fun _ _ _ h => h 9 (by decide)⟩⟩
  · exact ⟨0,by decide,by decide,fun _ _ _ h => h 0 (by decide)⟩

theorem induction (start : stage T d F m n p (m.R.emb 0))
    (step : ∀ i, stage T d F m n p i → stage T d F m n p (m.R.addFn i (m.R.emb 1))) :
    ∀ i, stage T d F m n p i := by
  obtain ⟨a,hb,hf,_,sat⟩ := stage_input T d F
  have eqv (i : m.D) : m.M.sat (set (parameters m n p) 0 i) a ↔ stage T d F m n p i :=
    sat m _ (n,p,i) (fun _ _ => rfl)
  intro i
  apply (eqv i).mp
  apply Str.induct m.ind _ a hb hf
  · intro z hz
    rw [(m.R.zero _).mp hz]
    exact (eqv _).mpr start
  · intro j k hk hj
    rw [← (m.R.succ_iff j k).mp hk]
    exact (eqv _).mpr (step j ((eqv _).mp hj))

def Ready (a t : m.R.Word) :=
  T.marked m n p d a → ∀ j c, T.child m n j a c → ∃ b, (m.R.stream m.ind).lookup t c b

def Advance :=
  let S := m.R.stream m.ind
  ∀ a t q, T.marked m n p (d+1) a → State T d F m n p a.code t q →
    Ready T d m n p a t →
    ∃ b q', S.entry a ∧ S.entry b ∧ F.row m n p t a b ∧
      F.aux m n p (S.store t a b) q' ∧ m.M.le (S.store t a b).scale n ∧ m.M.le q'.scale n

variable {T d F m n p} {t q a : m.R.Word} {i : m.D}

theorem ready (h : State T d F m n p a.code t q) : Ready T d m n p a t := by
  intro ha j c hc
  exact h.2.2.1 c ⟨Tree.marked_child ha hc,Word.code_lt_of_scale_lt m.ind (T.shorter hc)⟩

theorem fresh (h : State T d F m n p a.code t q) (b : m.R.Word) :
    ¬ (m.R.stream m.ind).lookup t a b := by
  rintro ⟨r,hr⟩
  exact (h.2.1 r a b hr).2 (m.R.refl _)

theorem start (T : Tree) (d : Nat) (hn : m.M.le (m.R.emb 1) n)
    (h : F.aux m n p (m.R.stream m.ind).empty (m.R.stream m.ind).empty) :
    stage T d F m n p (m.R.emb 0) := by
  let S := m.R.stream m.ind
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
  let S := m.R.stream m.ind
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
      · exact ⟨b,(S.lookup_store_iff hbr ea eb).mpr (Or.inr ⟨Word.code_inj m.ind he,rfl⟩)⟩
  · refine ⟨t,ht,q,hq,hstate.1,?_,?_,hstate.2.2.2⟩
    · exact fun r a b hr => next_iff.mpr (Or.inl (hstate.2.1 r a b hr))
    · intro a ha
      exact hstate.2.2.1 a ((next_iff.mp ha).resolve_right (fun e => existsKey ⟨a,e⟩))

theorem construct (hn : m.M.le (m.R.emb 1) n)
    (init : F.aux m n p (m.R.stream m.ind).empty (m.R.stream m.ind).empty)
    (advance : Advance T d F m n p) :
    let S := m.R.stream m.ind
    ∃ t : m.R.Word, m.M.le t.scale n ∧ ∃ q : m.R.Word, m.M.le q.scale n ∧
      S.checked (F.row m n p) t ∧ (∀ a, T.marked m n p (d+1) a ↔ ∃ b, S.lookup t a b) ∧
      F.aux m n p t q := by
  obtain ⟨t,ht,q,hq,hs⟩ := induction T d F m n p (start T d hn init)
    (fun _ => step advance) (m.R.addFn p.scale p.scale)
  refine ⟨t,ht,q,hq,hs.1,?_,hs.2.2.2⟩
  intro a
  constructor
  · intro ha
    have h := Tree.marked_bound ha
    exact hs.2.2.1 a ⟨ha,m.R.lt_of_lt_of_le a.code_lt_twice (m.R.add_le_add h h)⟩
  · rintro ⟨b,r,hr⟩
    exact (hs.2.1 _ _ _ hr).1

end SIT.ModelTable
