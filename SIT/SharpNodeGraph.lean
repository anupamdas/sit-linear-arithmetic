import SIT.SharpUWord

/-!
# Uniform arithmetic graphs of prefix code constructors

The free result is at slot zero and operand codes are at 2, 3 and 4.
Each constructor graph is selected with a correctness proof for all codes
in every zero-level model, including codes of nonstandard words. Closing
unused variables gives syntactic freshness off the argument list.
-/
namespace SIT.Sharp.Node
open Semantics FragPresentation Words Form Uniform
open FragU (cleanLength)

def args : Ctx where
  X m := Val m.D
  next := 5
  sat _ σ x := ∀ i, i < 5 → σ i = x i
  stable := by
    intro m σ x h j e v i hi
    rw [set_other (show i ≠ j by omega),h i hi]

theorem arg (i : Nat) (hi : i < 5) : Uniform.Num args (fun _ x => x i) := by
  refine ⟨.var i,?_,fun _ _ _ h => h _ hi⟩
  intro j e
  change 5 ≤ j at e
  simp [FragBuss.Term.omits,show j ≠ i by omega]

abbrev Property := ∀ m : World, Val m.D → Prop
def Supports (l : List Nat) (P : Property) :=
  ∀ (m : World) (σ τ : Val m.D), (∀ i ∈ l, σ i = τ i) → (P m σ ↔ P m τ)

structure Graph (l : List Nat) (P : Property) where
  body : Fm
  wf : body.WF
  fresh : ∀ j, j ∉ l → body.Fresh j
  sat : ∀ m σ, m.M.sat σ body ↔ P m σ
  functional : FragBuss.Formula
  bounded : functional.bounded = true
  reads : ∀ m σ, m.O.sat σ functional ↔ P m σ

private def closeOff (l : List Nat) : List Nat → Fm → Fm
  | [], a => a
  | j::js, a => if j ∈ l then closeOff l js a else all j (closeOff l js a)

private theorem close_wf {a : Fm} (h : a.WF) (l js : List Nat) : (closeOff l js a).WF := by
  induction js with
  | nil => exact h
  | cons _ _ ih => rw [closeOff]; split <;> exact ih

private theorem close_fresh {a : Fm} {l : List Nat} {j : Nat} (ne : j ∉ l)
    (js : List Nat) (h : j ∈ js ∨ a.Fresh j) : (closeOff l js a).Fresh j := by
  induction js with
  | nil => exact h.resolve_left (by simp)
  | cons k _ ih =>
    rw [closeOff]
    by_cases e : j = k
    · subst k; simp [ne,Fresh]
    simp only [List.mem_cons,e,false_or] at h
    split
    · exact ih h
    · exact Or.inr (ih h)

private theorem close_sat {l : List Nat} {P : Property} {a : Fm} (hp : Supports l P)
    (h : ∀ (m : World) σ, m.M.sat σ a ↔ P m σ) (js : List Nat) :
    ∀ (m : World) σ, m.M.sat σ (closeOff l js a) ↔ P m σ := by
  induction js with
  | nil => exact h
  | cons k _ ih =>
    rw [closeOff]
    split
    · exact ih
    · rename_i ne
      intro m σ
      have e (d : m.D) : P m (set σ k d) ↔ P m σ := by
        apply hp
        intro i mem
        exact set_other (show i ≠ k from fun eq => ne (eq ▸ mem)) _ _
      simp only [Str.sat,ih m,e]
      exact ⟨fun g => g (σ k),fun g _ => g⟩

private def place (a : Fm) :=
  all 5 (imp (Form.eq 5 2) (all 6 (imp (Form.eq 6 3) (all 7 (imp (Form.eq 7 4) a)))))

private def rename (x : Nat) := if x = 2 then 5 else if x = 3 then 6 else if x = 4 then 7 else 0

theorem graph {l : List Nat} {P : Property} (d : Uniform.Pred args P)
    (hp : Supports l P) (small : ∀ i ∈ l, i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) :
    Nonempty (Graph l P) := by
  obtain ⟨f,hf,df⟩ := d
  have b : Below 8 rename := by
    refine ⟨by decide,?_⟩
    intro i
    unfold rename
    split <;> first | decide | split <;> first | decide | split <;> decide
  obtain ⟨a,_,wa,_,da⟩ := Compiler.compile cleanLength (fun m => m.hl) f hf b
  have w : (place a).WF := ⟨trivial,trivial,trivial,wa⟩
  have v (m : World) (σ : Val m.D) : m.M.sat σ (place a) ↔ P m σ := by
    have eq (τ : Val m.D) : m.M.sat τ a ↔ P m (τ ∘ rename) :=
      (da m τ).trans (df m _ _ (fun _ _ => rfl))
    have agree : P m ((set (set (set σ 5 (σ 2)) 6 (σ 3)) 7 (σ 4)) ∘ rename) ↔ P m σ := by
      apply hp
      intro j mem
      rcases small j mem with rfl|rfl|rfl|rfl <;> rfl
    simp only [place,Form.eq,Str.sat,Str.atomic,eq,set_self,set_other (by decide : 2 ≠ 5),
      set_other (by decide : 3 ≠ 6),set_other (by decide : 3 ≠ 5),
      set_other (by decide : 4 ≠ 7),set_other (by decide : 4 ≠ 6),set_other (by decide : 4 ≠ 5)]
    exact ⟨fun h => agree.mp (h _ rfl _ rfl _ rfl),by
      rintro h _ rfl _ rfl _ rfl; exact agree.mpr h⟩
  refine ⟨⟨_,close_wf w l (place a).vars,?_,close_sat hp v _,f,hf,fun m σ => df m σ σ (fun _ _ => rfl)⟩⟩
  intro j ne
  exact close_fresh ne _ (Classical.or_iff_not_imp_left.mpr Form.fresh_of_not_mem_vars)

def G1 (d : Tok) : Property := fun m σ =>
  ∃ a : m.R.Word, a.code = σ 2 ∧ (m.R.word [d] ⋄ a).code = σ 0
def G2 (d : Tok) : Property := fun m σ =>
  ∃ a b : m.R.Word, a.code = σ 2 ∧ b.code = σ 3 ∧ (m.R.word [d] ⋄ a ⋄ b).code = σ 0
def G3 (d : Tok) : Property := fun m σ =>
  ∃ a b c : m.R.Word, a.code = σ 2 ∧ b.code = σ 3 ∧ c.code = σ 4 ∧
    (m.R.word [d] ⋄ a ⋄ b ⋄ c).code = σ 0

theorem graph1 (d : Tok) : Uniform.Pred args (G1 d) := by
  apply (arg 2 (by decide)).readWord
  intro Δ r e a ha
  exact ((WNum.word Δ [d]).cat ha).code.eq ((arg 0 (by decide)).lift e)

theorem graph2 (d : Tok) : Uniform.Pred args (G2 d) := by
  refine ((arg 2 (by decide)).readWord (F := fun m (σ : args.X m) a =>
    ∃ b : m.R.Word, b.code = σ 3 ∧ (m.R.word [d] ⋄ a ⋄ b).code = σ 0) ?_).congr ?_
  · intro Δ r e a ha
    apply ((arg 3 (by decide)).lift e).readWord
    intro Θ s g b hb
    exact ((WNum.word Θ [d]).cat ((ha.lift g).cat hb)).code.eq
      ((arg 0 (by decide)).lift (e.comp g))
  · intro m σ
    exact ⟨fun ⟨a,h,b,k,l⟩ => ⟨a,b,h,k,l⟩,fun ⟨a,b,h,k,l⟩ => ⟨a,h,b,k,l⟩⟩

theorem graph3 (d : Tok) : Uniform.Pred args (G3 d) := by
  refine ((arg 2 (by decide)).readWord (F := fun m (σ : args.X m) a =>
    ∃ b : m.R.Word, b.code = σ 3 ∧ ∃ c : m.R.Word, c.code = σ 4 ∧
      (m.R.word [d] ⋄ a ⋄ b ⋄ c).code = σ 0) ?_).congr ?_
  · intro Δ r e a ha
    apply ((arg 3 (by decide)).lift e).readWord
    intro Θ s g b hb
    apply ((arg 4 (by decide)).lift (e.comp g)).readWord
    intro Λ u h c hc
    exact ((WNum.word Λ [d]).cat ((ha.lift (g.comp h)).cat ((hb.lift h).cat hc))).code.eq
      ((arg 0 (by decide)).lift (e.comp (g.comp h)))
  · intro m σ
    exact ⟨fun ⟨a,h,b,k,c,l,p⟩ => ⟨a,b,c,h,k,l,p⟩,fun ⟨a,b,c,h,k,l,p⟩ => ⟨a,h,b,k,c,l,p⟩⟩

noncomputable def ctor1 (d : Tok) : Graph [0,2] (G1 d) :=
  Classical.choice (graph (graph1 d) (by
    intro m σ τ e
    simp only [G1,e 2 (by decide),e 0 (by decide)]) (by simp))

noncomputable def ctor (d : Tok) : Graph [0,2,3] (G2 d) :=
  Classical.choice (graph (graph2 d) (by
    intro m σ τ e
    simp only [G2,e 2 (by decide),e 3 (by decide),e 0 (by decide)]) (by simp))

noncomputable def ctor3 (d : Tok) : Graph [0,2,3,4] (G3 d) :=
  Classical.choice (graph (graph3 d) (by
    intro m σ τ e
    simp only [G3,e 2 (by decide),e 3 (by decide),e 4 (by decide),e 0 (by decide)]) (by simp))

end SIT.Sharp.Node
