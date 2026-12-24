import Bridge.NodeRule
import Bridge.NodeTruth

/-!
# Combining fixed lists of auxiliary lines over unchanged literal arguments

If each required line can either be read from the prefix or appended
by a fixed list of literal lines, then the entire family can be supplied
by one standard list. The argument uses induction only on that list.
-/
namespace SIT.Sharp.Recast.Node
variable [View]
open Syntax (printed block)
open Form Semantics Words
noncomputable section

omit [View] in
theorem closedScript {P : Type} {A : Fm} (h : Source A) :
    ∃ ds : List (Form P), Works [] A.embed ds := by
  obtain ⟨xs,t⟩ := Derive.template (Derive.embed (P := P) h) 0
  have e := t xs (fun _ hx _ => hx)
  rw [subst_embed] at e
  exact Recast.literal e

variable {P : Type}

def Goal (P : Type) := ∀ (m : World), (P → m.R.Word) → m.R.Word → Prop
def Target (P : Type) := ∀ (m : World), (P → m.R.Word) → m.R.Word

def Growing (G : Goal P) :=
  ∀ {m : World} {f : P → m.R.Word} {q r : m.R.Word}, G m f q → G m f (q ⋄ r)

def Supplies (G : Goal P) (t : Target P) :=
  ∃ ds : List (Form P), ∀ (m : World) (q : m.R.Word) (f : P → m.R.Word),
    Good q → (∀ i, (Syntax.exam m).form (f i)) → G m f q →
    Good (q ⋄ block f ds) ∧ m.stream.member (q ⋄ block f ds) (t m f)

variable {G : Goal P} {t : Target P}

omit [View] in
theorem Supplies.prior
    (h : ∀ (m : World) (q : m.R.Word) (f : P → m.R.Word), G m f q →
      m.stream.member q (t m f)) : Supplies G t := by
  refine ⟨[],?_⟩
  intro m q f g _ v
  have e : block f [] = m.stream.empty := rfl
  rw [e,rightId]
  exact ⟨g,h m q f v⟩

omit [View] in
theorem Supplies.script
    (ds : List (Form P))
    (h : ∀ (m : World) (q : m.R.Word) (f : P → m.R.Word),
      Good q → (∀ i, (Syntax.exam m).form (f i)) → G m f q →
      m.stream.accept (labels m) (q ⋄ block f ds) (t m f)) : Supplies G t := by
  refine ⟨ds,?_⟩
  intro m q f g hf v
  have a := h m q f g hf v
  exact ⟨a.1,m.stream.accept_member _ a⟩

omit [View] in
theorem Supplies.fixed {A : Fm} (ha : Source A)
    (e : ∀ (m : World) (q : m.R.Word) (f : P → m.R.Word), G m f q →
      t m f = m.R.word (word A)) : Supplies G t := by
  obtain ⟨ds,h⟩ := closedScript (P := P) ha
  apply Supplies.script ds
  intro m q f g hf v
  have a := h m q f g hf (fun i => (hf i).1.1.clean) (by simp)
  rw [printed,FragModal.Model.print_embed] at a
  rw [e m q f v]
  exact a

theorem Supplies.forward {W : List Nat} {i : P} {A : Form P}
    (e : ∀ (m : World) (q : m.R.Word) (f : P → m.R.Word), G m f q →
      m.R.word (QNames.headers W) ⋄ f i = printed f (wrapped W A)) :
    Supplies G (fun _ f => printed f ((all 0 (imp (hole i 0) A)).subst (SIT.pass W 0))) := by
  obtain ⟨ds,h⟩ := Node.forward W i A
  exact Supplies.script ds (fun m q f g hf v =>
    h m q f g hf (fun i => (hf i).1.1.clean) (e m q f v))

omit [View] in
theorem Supplies.collect {α : Type} (xs : List α) (T : α → Target P) (mono : Growing G)
    (h : ∀ a ∈ xs, Supplies G (T a)) :
    ∃ ds : List (Form P), ∀ (m : World) (q : m.R.Word) (f : P → m.R.Word),
      Good q → (∀ i, (Syntax.exam m).form (f i)) → G m f q →
      Good (q ⋄ block f ds) ∧ ∀ a ∈ xs, m.stream.member (q ⋄ block f ds) (T a m f) := by
  induction xs with
  | nil =>
    refine ⟨[],?_⟩
    intro m q f g _ _
    have e : block f [] = m.stream.empty := rfl
    rw [e,rightId]
    exact ⟨g,by simp⟩
  | cons a as ih =>
    obtain ⟨ds,r⟩ := h a (by simp)
    obtain ⟨es,s⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨ds ++ es,?_⟩
    intro m q f g hf v
    rw [Syntax.block_append,← assoc]
    obtain ⟨g',ha⟩ := r m q f g hf v
    obtain ⟨g'',hs⟩ := s m _ f g' hf (mono v)
    refine ⟨g'',?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|k
    · exact m.stream.member_left ha
    · exact hs b k

end
end SIT.Sharp.Recast.Node
