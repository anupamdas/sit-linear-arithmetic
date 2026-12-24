import Bridge.AxiomFill

/-!
# Literal Hilbert scripts for constructor premises

Each constructor needs one fixed proof removing a wrapper, printed
at the selected predicate letters. There is no traversal of a model
formula in this construction. The traversal is of a standard axiom
diagram and the resulting list is chosen before choosing the model.
-/
namespace SIT.Sharp.Recast.Axiom
variable [View]
open Syntax Words Build Node
open Recast.Names (Valid)
open QNames (headers)
noncomputable section
variable {m : World} {p q : m.R.Word} {k : Nat} {W : List Nat}
    {u : Data p k W} {ρ f : Env m} {a b c : Term} {d : Tok}

def Ready (W : List Nat) (f : Env m) (q : m.R.Word) (ps : List F) :=
  ∀ B ∈ ps, m.stream.member q (printed f (B.subst (SIT.pass W 0)))

omit [View] in
theorem Ready.append {v : m.R.Word} {ps : List F} (h : Ready W f q ps) :
    Ready W f (q ⋄ v) ps :=
  fun B hb => m.stream.member_left (h B hb)

omit [View] in
theorem ready_join {ps qs : List F} (h : Ready W f q ps) (g : Ready W f q qs) :
    Ready W f q (ps ++ qs) :=
  fun B hb => (List.mem_append.mp hb).elim (h B) (g B)

def Offers (W : List Nat) (ts : List Term) (ps : List F) :=
  ∃ ds : List F, ∀ {m : World} {p q : m.R.Word} {k : Nat} {u : Data p k W}
    {ρ f : Env m}, (∀ i, Valid (f i)) → (∀ i ∈ ts, Known u ρ f i) →
    Recast.Good q → Recast.Good (q ⋄ block f ds) ∧ Ready W f (q ⋄ block f ds) ps

variable {ts us : List Term} {ps qs : List F}

theorem Offers.empty (W : List Nat) (ts : List Term) : Offers W ts [] := by
  refine ⟨[],?_⟩
  intro m p q k u ρ f _ _ g
  have e : block f [] = m.stream.empty := rfl
  rw [e,rightId]
  exact ⟨g,by simp [Ready]⟩

theorem Offers.weaken (h : Offers W ts ps) (e : ∀ i ∈ ts, i ∈ us) :
    Offers W us ps := by
  obtain ⟨ds,h⟩ := h
  exact ⟨ds,fun hf hs => h hf (fun i hi => hs i (e i hi))⟩

theorem Offers.join (h : Offers W ts ps) (g : Offers W ts qs) :
    Offers W ts (ps ++ qs) := by
  obtain ⟨ds,h⟩ := h
  obtain ⟨es,g⟩ := g
  refine ⟨ds ++ es,?_⟩
  intro m p q k u ρ f hf hs hq
  obtain ⟨v,rv⟩ := h hf hs hq
  obtain ⟨w,rw⟩ := g hf hs v
  rw [block_append,← assoc]
  exact ⟨w,ready_join rv.append rw⟩

theorem Offers.concat (h : Offers W ts ps) (g : Offers W us qs) :
    Offers W (ts ++ us) (ps ++ qs) :=
  (h.weaken (fun _ e => List.mem_append_left _ e)).join
    (g.weaken (fun _ e => List.mem_append_right _ e))

theorem Offers.top (A : F) (h : Offers W ts ps)
    (e : ∀ {m : World} {p : m.R.Word} {k : Nat} {u : Data p k W} {ρ f : Env m},
      (∀ i ∈ a::ts, Known u ρ f i) →
        m.R.word (headers W) ⋄ f a = printed f (wrapped W A)) :
    Offers W (a::ts) (Form.all 0 (.imp (.hole a 0) A)::ps) := by
  have sub := h.weaken (us := a::ts) (fun _ h => List.mem_cons_of_mem _ h)
  suffices Offers W (a::ts) [Form.all 0 (.imp (.hole a 0) A)] from this.join sub
  obtain ⟨ds,forward⟩ := Node.forward W a A
  refine ⟨ds,?_⟩
  intro m p q k u ρ f hf hs hq
  have done := forward m q f hq (fun i => (hf i).1) (fun i => (hf i).2) (e hs)
  refine ⟨done.1,?_⟩
  intro B hb
  cases List.mem_singleton.mp hb
  exact m.stream.accept_member _ done

namespace Term
def equations : Term → List F
  | one d a => eq1 d (.one d a) a :: a.equations
  | two d a b => eq2 d (.two d a b) a b :: (a.equations ++ b.equations)
  | three d a b c => eq3 d (.three d a b c) a b c ::
    (a.equations ++ b.equations ++ c.equations)
  | _ => []

def leaves : Term → List F
  | one _ a => a.leaves
  | two _ a b => a.leaves ++ b.leaves
  | three _ a b c => a.leaves ++ b.leaves ++ c.leaves
  | t => t.ps

theorem split (r : Term) {A : F} (h : A ∈ r.ps) :
    A ∈ r.equations ∨ A ∈ r.leaves := by
  induction r with
  | name | arg | matrix | lit => exact .inr h
  | one _ _ ih =>
    simp only [ps,List.mem_cons] at h
    simp only [equations,leaves,List.mem_cons]
    exact h.elim (fun e => .inl (.inl e)) (fun a => (ih a).imp Or.inr id)
  | two _ _ _ ih jh =>
    simp only [ps,List.mem_cons,List.mem_append] at h
    simp only [equations,leaves,List.mem_cons,List.mem_append]
    rcases h with e|a|b
    · exact .inl (.inl e)
    · exact (ih a).imp (Or.inr ∘ Or.inl) Or.inl
    · exact (jh b).imp (Or.inr ∘ Or.inr) Or.inr
  | three _ _ _ _ ih jh kh =>
    simp only [ps,List.mem_cons,List.mem_append] at h
    simp only [equations,leaves,List.mem_cons,List.mem_append]
    rcases h with e|(a|b)|c
    · exact .inl (.inl e)
    · exact (ih a).imp (Or.inr ∘ Or.inl ∘ Or.inl) (Or.inl ∘ Or.inl)
    · exact (jh b).imp (Or.inr ∘ Or.inl ∘ Or.inr) (Or.inl ∘ Or.inr)
    · exact (kh c).imp (Or.inr ∘ Or.inr) Or.inr

theorem offers (W : List Nat) (r : Term) (h : r.valid) : Offers W r.subs r.equations := by
  induction r with
  | name | arg | matrix | lit => exact Offers.empty W _
  | one d a ih =>
    have hv := h
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    apply Offers.top (raw1 d a) (ih hv.2)
    intro m p k u ρ f hs
    rw [List.forall_mem_cons] at hs
    exact get1 h hs.1 (hs.2 a a.root_in)
  | two d a b ih jh =>
    have hv := h
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    apply Offers.top (raw2 d a b) ((ih hv.1.2).concat (jh hv.2))
    intro m p k u ρ f hs
    rw [List.forall_mem_cons,List.forall_mem_append] at hs
    exact get2 h hs.1 (hs.2.1 a a.root_in) (hs.2.2 b b.root_in)
  | three d a b c ih jh kh =>
    have hv := h
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    apply Offers.top (raw3 d a b c) (((ih hv.1.1.2).concat (jh hv.1.2)).concat (kh hv.2))
    intro m p k u ρ f hs
    rw [List.forall_mem_cons,List.forall_mem_append,List.forall_mem_append] at hs
    exact get3 h hs.1 (hs.2.1.1 a a.root_in) (hs.2.1.2 b b.root_in) (hs.2.2 c c.root_in)
end Term
end
end SIT.Sharp.Recast.Axiom
