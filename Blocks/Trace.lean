import Blocks.Compact

/-!
# Standard traces and the precise modal conclusion

The hypothesis 'FiniteSeparation' is the model construction demanded
of the concrete arithmetization. Nothing here infers this hypothesis
from correctness on standard numerals.
-/

namespace Blocks
open SIT SIT.Form SIT.Semantics SIT.FragBuss

variable {B : Fm → Fm} {Γ : Fm → Prop}

structure Closed (Γ : Fm → Prop) : Prop where
  thm : ∀ a, Proves S a → Γ a
  mp : ∀ a b, Γ (imp a b) → Γ a → Γ b
  gen : ∀ x a, Γ a → Γ (all x a)

def IsTrace {D : Type} (M : Str D) (B : Fm → Fm) (Γ : Fm → Prop) :=
  ∀ a σ, M.sat σ (B a) ↔ Γ a

structure Fixed (B : Fm → Fm) : Prop where
  d1 : ∀ a, Proves S a → Proves S (B a)
  d2 : ∀ a b, Proves S (imp (B (imp a b)) (imp (B a) (B b)))
  gen : ∀ i a, Proves S (imp (B a) (B (all i a)))

theorem IsTrace.closed {D : Type} [Nonempty D] {M : Str D} (tr : IsTrace M B Γ)
    (h : RelModels M) (f : Fixed B) : Closed Γ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty D)
  let σ : Val D := fun _ => x
  exact ⟨fun a ha => (tr a σ).mp (sound h (f.d1 _ ha) σ),
    fun a b hab ha => (tr b σ).mp
      (sound h (f.d2 _ _) σ ((tr _ σ).mpr hab) ((tr _ σ).mpr ha)),
    fun i a ha => (tr _ σ).mp (sound h (f.gen i _) σ ((tr _ σ).mpr ha))⟩

def FiniteSeparation (B : Fm → Fm) (Γ : Fm → Prop) :=
  ∀ p f : List Fm, (∀ a ∈ p, Γ a) → (∀ a ∈ f, ¬ Γ a) →
  ∃ (D : Type) (_ : Nonempty D) (M : Str D), RelModels M ∧
     (∀ a ∈ p, M.Valid (B a)) ∧ (∀ a ∈ f, M.Valid (neg (B a)))

inductive Req (B : Fm → Fm) (Γ : Fm → Prop) : Fm → Prop where
  | pind {a} : PindAx a → Req B Γ a
  | pos {a} : Γ a → Req B Γ (B a)
  | neg {a} : ¬ Γ a → Req B Γ (Form.neg (B a))

theorem Req.reduce {l : List Fm} (hl : Compact.Part (Req B Γ) l) :
    ∃ p f : List Fm, (∀ a ∈ p, Γ a) ∧ (∀ a ∈ f, ¬ Γ a) ∧
      ∀ {D : Type} (M : Str D), RelModels M → (∀ a ∈ p, M.Valid (B a)) →
        (∀ a ∈ f, M.Valid (Form.neg (B a))) → M.Models l := by
  induction l with
  | nil => exact ⟨[],[],by simp,by simp,fun _ _ _ _ _ ha => by cases ha⟩
  | cons a l ih =>
    obtain ⟨p,f,hp,hf,h⟩ := ih (fun _ hu => hl _ (List.mem_cons_of_mem _ hu))
    cases hl a (by simp) with
    | pind ha =>
      refine ⟨p,f,hp,hf,?_⟩
      intro D M hm up uf b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact hm.instances _ ha
      · exact h M hm up uf _ hb
    | @pos a ha =>
      refine ⟨a::p,f,?_,hf,?_⟩
      · simpa only [List.forall_mem_cons] using And.intro ha hp
      intro D M hm up uf b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact up _ (by simp)
      · exact h M hm (fun _ hu => up _ (List.mem_cons_of_mem _ hu)) uf _ hb
    | @neg a ha =>
      refine ⟨p,a::f,hp,?_,?_⟩
      · simpa only [List.forall_mem_cons] using And.intro ha hf
      intro D M hm up uf b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact uf _ (by simp)
      · exact h M hm up (fun _ hu => uf _ (List.mem_cons_of_mem _ hu)) _ hb

theorem FiniteSeparation.trace (h : FiniteSeparation B Γ) (hw : ∀ a, (B a).WF) :
    ∃ (D : Type) (_ : Nonempty D) (M : Str D), RelModels M ∧ IsTrace M B Γ := by
  have good : ∀ f, Req B Γ f → f.WF := by
    intro f hf
    cases hf with
    | pind hp => exact hp.wf
    | pos => exact hw _
    | neg => exact hw _
  have fin : ∀ l, Compact.Part (Req B Γ) l →
      ∃ (D : Type) (_ : Nonempty D) (M : Str D),
        M.Models (l ++ base) ∧ FragCalc.Induction noInd M := by
    intro l hl
    obtain ⟨p,f,hp,hf,g⟩ := Req.reduce hl
    obtain ⟨D,hd,M,hm,up,uf⟩ := h p f hp hf
    refine ⟨D,hd,M,?_,fun _ he => by contradiction⟩
    exact fun a ha => (List.mem_append.mp ha).elim (g M hm up uf _) (hm.fixed a)
  obtain ⟨D,hd,M,hb,_,m⟩ := Compact.compactness base_good good fin
  refine ⟨D,hd,M,⟨hb,fun a ha => m a (.pind ha)⟩,?_⟩
  intro a σ
  exact ⟨fun s => Classical.byContradiction fun n => m _ (.neg n) σ s,
    fun u => m _ (.pos u) σ⟩

theorem trace_iff (hw : ∀ a, (B a).WF) (fx : Fixed B)
    (sep : ∀ Δ, Closed Δ → FiniteSeparation B Δ) :
    (∃ (D : Type) (_ : Nonempty D) (M : Str D), RelModels M ∧ IsTrace M B Γ) ↔
      Closed Γ := by
  constructor
  · rintro ⟨_,_,_,hm,tr⟩
    exact tr.closed hm fx
  · exact fun hc => (sep _ hc).trace hw

def truth : Fm → Prop := standard.graphs.Valid
theorem truth_closed : Closed truth :=
  ⟨fun _ h => sound standard_models h, fun _ _ hi ha σ => hi σ (ha σ),
    fun x _ h σ d => h (set σ x d)⟩

def Correct (B : Fm → Fm) := IsTrace standard.graphs B (Proves S)

def Con (B : Fm → Fm) := neg (B bot)
def sit (B : Fm → Fm) := imp (Con B) (neg (B (Con B)))
def d3 (B : Fm → Fm) (f : Fm) := imp (B f) (B (B f))

theorem Correct.con (h : Correct B) : truth (Con B) :=
  fun σ e => consistent ((h _ σ).mp e)


theorem all_closed : Closed (fun _ => True) :=
  ⟨fun _ _ => trivial,fun _ _ _ _ => trivial,fun _ _ _ => trivial⟩

theorem not_provable_con (sep : FiniteSeparation B (fun _ => True)) :
    ¬ Proves S (Con B) := by
  obtain ⟨_,hd,M,hm,hb,_⟩ := sep [bot] [] (by simp) (by simp)
  obtain ⟨d⟩ := hd
  exact fun hp => sound hm hp (fun _ => d) (hb bot (by simp) (fun _ => d))

/-- The unrestricted finite separation property already supplies an S-model
of inconsistency. This is used to justify the negative requirement B(C)
in the standard truth trace. Soundness on its own only gives truth of C. -/
theorem countermodel (h : Correct B) (sep : ∀ Δ, Closed Δ → FiniteSeparation B Δ) :
    ∃ (D : Type) (_ : Nonempty D) (M : Str D), RelModels M ∧
      M.Valid (Con B) ∧ M.Valid (B (Con B)) ∧ M.Valid (neg (B (B (Con B)))) := by
  have nb : ¬ truth bot := fun g => g (fun _ => 0) (fun _ => rfl)
  have nc : ¬ truth (B (Con B)) := fun g =>
    not_provable_con (sep _ all_closed) ((h _ _).mp (g (fun _ => 0)))
  obtain ⟨D,hd,M,hm,hb,hn⟩ := sep _ truth_closed [Con B] [bot,B (Con B)]
    (by simpa using h.con) (by simpa using And.intro nb nc)
  exact ⟨D,hd,M,hm,hn _ (by simp),hb _ (by simp),hn _ (by simp)⟩

theorem negative (h : Correct B) (sep : ∀ Δ, Closed Δ → FiniteSeparation B Δ) :
    ¬ Proves S (sit B) ∧ ¬ Proves S (d3 B (Con B)) := by
  obtain ⟨_,hd,_,hm,hc,hb,hn⟩ := countermodel h sep
  obtain ⟨x⟩ := hd
  exact ⟨fun p => sound hm p (fun _ => x) (hc _) (hb _),
    fun p => hn (fun _ => x) (sound hm p _ (hb _))⟩

theorem negative_sit (h : Correct B) (sep : FiniteSeparation B truth) :
    ¬ Proves S (sit B) := by
  have nb : ¬ truth bot := fun g => g (fun _ => 0) (fun _ => rfl)
  obtain ⟨_,hd,_,hm,hb,hn⟩ := sep [Con B] [bot] (by simpa using h.con) (by simpa)
  obtain ⟨x⟩ := hd
  exact fun p => sound hm p (fun _ => x) (hn _ (by simp) _) (hb _ (by simp) _)

end Blocks

