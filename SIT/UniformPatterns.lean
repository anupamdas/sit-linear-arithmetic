import SIT.ModelPatterns
import SIT.UniformCat

/-!
# Uniform bounded matching of finite patterns

Intermediate results of concatenations need not be computed on arbitrary
inputs to the test. A successful match exhibits them as factors of the
candidate, so their scales are bounded by its scale. This works even
when the candidate and parameters have nonstandard length.
-/

namespace SIT.UniformB
open Semantics Words
open Param (Model Ctx Proj Ext WFun Fun)

variable {Γ Δ : Ctx} {r : Proj Δ Γ} {f g : WFun Γ} {a : Fun Γ}

/-- A standard numeral can be tested using the value itself as a bound. -/
theorem Num.eqEmb (ha : Num Γ a) (k : Constants Γ) (n : Nat) :
    Pred Γ (fun m x => a m x = m.R.emb n) := by
  induction n generalizing Γ with
  | zero => exact ha.zero
  | succ n ih =>
    refine Pred.congr (p := fun m x => ∃ b, m.M.le b (a m x) ∧
        b = m.R.emb n ∧ m.R.addFn b (m.R.emb 1) = a m x) ?_ ?_
    · apply Pred.bex ha
      intro Δ r e b hb
      exact (ih hb (k.lift e)).and (hb.add (k.one.lift e) (ha.lift e))
    · intro m x
      constructor
      · rintro ⟨_,_,rfl,h⟩
        rw [← h,m.R.add_emb]
      · intro h
        dsimp only
        rw [h]
        exact ⟨_,(m.R.le _ _).mpr (Nat.le_succ n),rfl,m.R.add_emb n 1⟩

/-- Lexicographic comparison coincides with numeric comparison of sentinel codes. -/
theorem code_le_iff {m : Model} (u v : m.R.Word) :
    m.M.le u.code v.code ↔
    m.M.le u.scale v.scale ∧ (u.scale = v.scale → m.M.le u.raw v.raw) := by
  constructor
  · intro h
    refine ⟨m.R.le_of_not_lt (fun lt =>
      RingOps.Word.code_lt_of_scale_lt m.ind (a := v) (b := u) lt h), ?_⟩
    intro e
    rwa [RingOps.Word.code,RingOps.Word.code,e,m.R.add_le] at h
  · rintro ⟨h,h'⟩
    rcases m.R.lt_or_eq_of_le h with lt | e
    · exact m.R.le_of_lt (RingOps.Word.code_lt_of_scale_lt m.ind lt)
    · rw [RingOps.Word.code,RingOps.Word.code,e,m.R.add_le]
      exact h' e

theorem WNum.codeLe (hf : WNum Γ f) (hg : WNum Γ g) :
    Pred Γ (fun m x => m.M.le (f m x).code (g m x).code) :=
  ((hf.scale.le hg.scale).and ((hf.scale.eq hg.scale).imp (hf.raw.le hg.raw))).congr
    fun m x => (code_le_iff (m := m) (f m x) (g m x)).symm

/-- Test the value of a word expression against a named word. -/
structure WordGraph (Γ : Ctx) (f : WFun Γ) : Prop where
  test : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r →
    ∀ {g : WFun Δ}, WNum Δ g → Pred Δ (fun m x => f m (r m x) = g m x)

theorem WNum.graph (h : WNum Γ f) : WordGraph Γ f :=
  ⟨fun e _ hg => (h.lift e).eq hg⟩

theorem WordGraph.cat (k : Constants Γ) (hf : WordGraph Γ f) (hg : WordGraph Γ g) :
    WordGraph Γ (fun m x => RingOps.Word.cat m.ind (f m x) (g m x)) := by
  constructor
  intro Δ r e w hw
  refine Pred.congr (p := fun m x =>
    ∃ u : m.R.Word, m.M.le u.scale (w m x).scale ∧
    ∃ v : m.R.Word, m.M.le v.scale (w m x).scale ∧
    f m (r m x) = u ∧ g m (r m x) = v ∧ w m x = RingOps.Word.cat m.ind u v) ?_ ?_
  · apply Pred.exWord2 (k.lift e) hw.scale
    intro Θ s j u v hu hv
    exact (hf.test (e.comp j) hu).and ((hg.test (e.comp j) hv).and ((hw.lift j).cat hu hv))
  · intro m x
    constructor
    · rintro ⟨_,_,_,_,rfl,rfl,h⟩
      exact h.symm
    · intro h
      dsimp only
      rw [← h]
      exact ⟨_,RingOps.Word.left_le_cat_scale m.ind _ _,
        _,RingOps.Word.right_le_cat_scale m.ind _ _,rfl,rfl,rfl⟩

theorem WordGraph.token (k : Constants Γ) (t : Tok) :
    WordGraph Γ (fun m _ => m.R.word [t]) := by
  constructor
  intro Δ r e w hw
  refine ((hw.scale.eq (k.sixteen.lift e)).and (hw.raw.eqEmb (k.lift e) (digit t))).congr ?_
  intro m x
  change ((w m x).scale = (m.R.word [t]).scale ∧
    (w m x).raw = (m.R.word [t]).raw) ↔ _
  exact ⟨fun h => (RingOps.Word.ext h.1 h.2).symm,
    fun h => ⟨congrArg RingOps.Word.scale h.symm,congrArg RingOps.Word.raw h.symm⟩⟩

theorem WordGraph.word (k : Constants Γ) (ts : List Tok) :
    WordGraph Γ (fun m _ => m.R.word ts) := by
  induction ts with
  | nil => exact k.empty.graph
  | cons t ts ih =>
    have h : (fun (m : Model) (_ : Γ.X m) => m.R.word (t :: ts)) =
        fun m _ => RingOps.Word.cat m.ind (m.R.word [t]) (m.R.word ts) := by
      funext m _
      exact m.R.word_append m.ind [t] ts
    rw [h]
    exact WordGraph.cat k (WordGraph.token k t) ih

end SIT.UniformB

namespace SIT.ModelSchema
open Semantics Words UniformB
open Param (Model Ctx Proj Ext WFun Fun)

variable {Γ Δ : Ctx} {r : Proj Δ Γ} {f : WFun Γ}
    {g : ∀ m, Γ.X m → Syntax m} {ρ : Nat → WFun Γ}

/-- The syntax tests may depend on parameters in the context, e.g.
    a storage bound supplied by the input proof. -/
structure Bounded (Γ : Ctx) (g : ∀ m, Γ.X m → Syntax m) : Prop where
  k : Constants Γ
  form : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {f : WFun Δ}, WNum Δ f →
    Pred Δ (fun m x => (g m (r m x)).form (f m x))
  name : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {f : WFun Δ}, WNum Δ f →
    Pred Δ (fun m x => (g m (r m x)).name (f m x))
  matrix : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {f : WFun Δ}, WNum Δ f →
    Pred Δ (fun m x => (g m (r m x)).matrix (f m x))

theorem Bounded.lift (h : Bounded Γ g) (e : Ext Δ Γ r) :
    Bounded Δ (fun m x => g m (r m x)) :=
  ⟨h.k.lift e, fun {_ _} u {_} hf => h.form (e.comp u) hf,
    fun {_ _} u {_} hf => h.name (e.comp u) hf,
    fun {_ _} u {_} hf => h.matrix (e.comp u) hf⟩

theorem Bounded.kind (h : Bounded Γ g) (e : Ext Δ Γ r) (j : Kind)
    {u : WFun Δ} (hu : WNum Δ u) :
    Pred Δ (fun m x => j.test (g m (r m x)) (u m x)) := by
  cases j
  · exact h.name e hu
  · exact h.form e hu
  · exact h.matrix e hu

theorem Expr.graph (k : Constants Γ) (hr : ∀ i, WNum Γ (ρ i)) (a : Expr) :
    WordGraph Γ (fun m x => a.eval m (fun i => ρ i m x)) := by
  induction a with
  | arg i => exact (hr i).graph
  | lit ts => exact WordGraph.word k ts
  | tag t a ih => exact WordGraph.cat k (WordGraph.token k t) ih
  | cat a b ih jh => exact WordGraph.cat k ih jh

private theorem basic_bounded (k : Constants Γ) (hf : WNum Γ f) (bs : List Fm) :
    Pred Γ (fun m x => ∃ A ∈ bs, m.R.word (word A) = f m x) := by
  induction bs with
  | nil => exact (hf.eq hf).neg.congr (by intro m x; simp)
  | cons A bs ih =>
    have h := (WordGraph.word k (word A)).test
      (r := fun _ x => x) (Δ := Γ) ⟨fun _ h => h,fun h => h⟩ hf
    exact (h.or ih).congr (by intro m x; simp)

theorem Query.bounded (h : Bounded Γ g) (hf : WNum Γ f)
    (hr : ∀ i, WNum Γ (ρ i)) (q : Query) :
    Pred Γ (fun m x => q.eval (g m x) (f m x) (fun i => ρ i m x)) := by
  induction q generalizing Γ with
  | bind j p ih =>
    refine Pred.congr (p := fun m x => ∃ u : m.R.Word,
      m.M.le u.scale (f m x).scale ∧ m.M.le u.code (f m x).code ∧
      j.test (g m x) u ∧ p.eval (g m x) (f m x) (extend (fun i => ρ i m x) u)) ?_ ?_
    · apply Pred.exWord h.k hf.scale
      intro Δ r e u hu
      refine (hu.codeLe (hf.lift e)).and ((h.kind e j hu).and ?_)
      let σ : Nat → WFun Δ := fun i m x => extend (fun i => ρ i m (r m x)) (u m x) i
      apply ih (ρ := σ) (h.lift e) (hf.lift e)
      intro i
      cases i with
      | zero => exact hu
      | succ i => exact (hr i).lift e
    · intro m x
      constructor
      · rintro ⟨u,_,hc,hj,hp⟩
        exact ⟨u,hc,hj,hp⟩
      · rintro ⟨u,hc,hj,hp⟩
        exact ⟨u,((code_le_iff (m := m) _ _).mp hc).1,hc,hj,hp⟩
  | either p q ih jh => exact (ih h hf hr).or (jh h hf hr)
  | both p q ih jh => exact (ih h hf hr).and (jh h hf hr)
  | different i j => exact ((hr i).eq (hr j)).neg
  | matchWord a =>
    exact (a.graph h.k hr).test (r := fun _ x => x) (Δ := Γ)
      ⟨fun _ h => h,fun h => h⟩ hf
  | basic => exact basic_bounded h.k hf Arithmetic.base

/-- Restrict recognizers to a supplied scale bound. -/
def Syntax.cap {m : Model} (g : Syntax m) (n : m.D) : Syntax m where
  form u := m.M.le u.scale n ∧ g.form u
  name u := m.M.le u.scale n ∧ g.name u
  matrix u := m.M.le u.scale n ∧ g.matrix u

theorem Kind.cap {m : Model} (g : Syntax m) {n : m.D}
    {u : m.R.Word} (hu : m.M.le u.scale n) (k : Kind) :
    k.test (g.cap n) u ↔ k.test g u := by
  cases k <;> exact and_iff_right hu

theorem Query.cap {m : Model} (g : Syntax m) {n : m.D}
    {w : m.R.Word} (hw : m.M.le w.scale n) (σ : Nat → m.R.Word) (q : Query) :
    q.eval (g.cap n) w σ ↔ q.eval g w σ := by
  induction q generalizing σ with
  | bind k p ih =>
    rw [eval,eval]
    exact exists_congr fun u => and_congr_right fun hu =>
      and_congr (k.cap g (m.R.trans ((code_le_iff (m := m) _ _).mp hu).1 hw)) (ih _)
  | either p q ih jh => exact or_congr (ih σ) (jh σ)
  | both p q ih jh => exact and_congr (ih σ) (jh σ)
  | different | matchWord | basic => exact Iff.rfl

end SIT.ModelSchema
