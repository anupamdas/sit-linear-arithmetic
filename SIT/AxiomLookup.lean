import SIT.AxiomFrame
import SIT.NameProof

/-!
# Reading all displayed subterms of an axiom from a checked table

Induction is only on the standard finite pattern. A parameter may be an
arbitrarily long formula or name in the model. Each formula child of an
inspected constructor is reached through the same bounded scan used by
the table. Each name child has its own recorded description witness.
-/
namespace SIT.AxiomFrame.Term
open Semantics.RingOps Scan Words
open Scan.Grammar (counts slots formTags Args Tallies)
open Param (Model)
open NodeLayout (Data layout)
open BodyPass.Layout (Kind node_at node_unary node_binary node_ternary input_form)
open NameDescriptions (headers Describes)
open ModelMark.Grammar (imp_child iff_child neg_child all_child bd_child)
variable {m : Model} {k j : Nat} {W : List Nat} {A : Fm} {p t : m.R.Word}
    {h : Data W k A p t} {x y z a b c : m.R.Word} {d : Tok} {u v w : Bool}
    {ρ : Env m} {r i : Term}

theorem kind (g : r.valid) (s : r.checks ρ) : Kind counts m r.flag (r.eval ρ) := by
  induction r with
  | name | arg => exact s
  | matrix => exact s.1
  | lit i => exact Word.var_name m.ind m.R i
  | one d a ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨hd,e⟩,ga⟩ := g
    apply (Tallies.tag_form_iff d hd).mpr
    rw [e]
    exact Args.single (ih ga s)
  | two d a b ih jh =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨hd,e⟩,ga⟩,gb⟩ := g
    apply (Tallies.tag_form_iff d hd).mpr
    rw [e]
    exact Args.pair (ih ga s.1) (jh gb s.2)
  | three d a b c ih jh kh =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨⟨hd,e⟩,ga⟩,gb⟩,gc⟩ := g
    apply (Tallies.tag_form_iff d hd).mpr
    rw [e,assoc]
    exact Args.triple (ih ga s.1) (jh gb s.2.1) (kh gc s.2.2)

private abbrev Mark (h : Data W k A p t) (j : Nat) (a : m.R.Word) :=
  counts.markGrammar.tree.marked m h.cap p j a

private abbrev Input (h : Data W k A p t) (u : Bool) (a x : m.R.Word) :=
  (layout W).input counts m h.cap t u a x

private def Entry (h : Data W k A p t) (u : Bool) (a x : m.R.Word) :=
  if u then (m.R.stream m.ind).lookup t a x else Describes W h.cap a x

private def Seen (h : Data W k A p t) (j : Nat) (u : Bool) (a x : m.R.Word) :=
  Entry h u a x ∧ (u → Mark h j a)

private theorem name_seen (e : Input h false a x) : Seen h j false a x :=
  ⟨e,by simp⟩

private theorem child1 (e : slots d = [u]) (ha : Input h u a x)
    (mark : Mark h j (m.R.word [d] ⋄ a)) : Seen h (j+1) u a x := by
  cases d <;> simp [slots] at e <;> subst u
  · exact name_seen ha
  · exact ⟨(input_form ha).2,fun _ =>
      ModelMark.Tree.marked_child mark (neg_child (input_form ha).1)⟩

private theorem child2 (e : slots d = [u,v]) (ha : Input h u a x) (hb : Input h v b y)
    (mark : Mark h j (m.R.word [d] ⋄ a ⋄ b)) :
    Seen h (j+1) u a x ∧ Seen h (j+1) v b y := by
  cases d <;> simp [slots] at e <;> obtain ⟨rfl,rfl⟩ := e
  all_goals try exact ⟨name_seen ha,name_seen hb⟩
  case imp =>
    have child := imp_child (input_form ha).1 (input_form hb).1
    exact ⟨⟨(input_form ha).2,fun _ => ModelMark.Tree.marked_child mark (child false)⟩,
      (input_form hb).2,fun _ => ModelMark.Tree.marked_child mark (child true)⟩
  case iff =>
    have child := iff_child (input_form ha).1 (input_form hb).1
    exact ⟨⟨(input_form ha).2,fun _ => ModelMark.Tree.marked_child mark (child false)⟩,
      (input_form hb).2,fun _ => ModelMark.Tree.marked_child mark (child true)⟩
  case all =>
    exact ⟨name_seen ha,(input_form hb).2,fun _ => ModelMark.Tree.marked_child mark
      (all_child (show Describes W h.cap a x from ha).out.1 (input_form hb).1)⟩

private theorem child3 (e : slots d = [u,v,w]) (ha : Input h u a x) (hb : Input h v b y)
    (hc : Input h w c z) (mark : Mark h j (m.R.word [d] ⋄ a ⋄ b ⋄ c)) :
    Seen h (j+1) u a x ∧ Seen h (j+1) v b y ∧ Seen h (j+1) w c z := by
  cases d <;> simp [slots] at e <;> obtain ⟨rfl,rfl,rfl⟩ := e
  all_goals try exact ⟨name_seen ha,name_seen hb,name_seen hc⟩
  exact ⟨name_seen ha,name_seen hb,(input_form hc).2,fun _ =>
    ModelMark.Tree.marked_child mark (bd_child (show Describes W h.cap a x from ha).out.1
      (show Describes W h.cap b y from hb).out.1 (input_form hc).1)⟩


private def Found (h : Data W k A p t) (ρ : Env m) (i : Term) :=
  Kind counts m i.flag (i.eval ρ) ∧ ∃ x, Entry h i.flag (i.eval ρ) x ∧
    (0 < i.level → (layout W).node counts m h.cap t (i.eval ρ) x)

private theorem found_self (g : r.valid) (s : r.checks ρ)
    (room : j + r.level ≤ k+1) (e : Seen h j r.flag (r.eval ρ) x) :
    Found h ρ r := by
  refine ⟨kind g s,x,e.1,?_⟩
  intro pos
  have hf : r.flag := by cases r <;> simp_all only [level,flag,Nat.lt_irrefl]
  have ent := e.1
  rw [Entry,if_pos hf] at ent
  exact node_at h.checked ent (e.2 hf) (by omega)

private theorem descend (g : r.valid) (s : r.checks ρ)
    (room : j + r.level ≤ k+1) (e : Seen h j r.flag (r.eval ρ) x)
    (hi : i ∈ r.subs) : Found h ρ i ∧ Inside (i.eval ρ) (r.eval ρ) := by
  have self := found_self g s room e
  induction r generalizing j x with
  | name | lit | arg | matrix =>
    simp only [subs,List.mem_singleton] at hi
    subst i
    exact ⟨self,Inside.refl _⟩
  | one d a ih =>
    rw [subs,List.mem_cons] at hi
    rcases hi with rfl|hi
    · exact ⟨self,Inside.refl _⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨_,ds⟩,ga⟩ := g
    rw [level] at room
    have mark := e.2 rfl
    have hx := node_at h.checked (show (m.R.stream m.ind).lookup t
      (m.R.word [d] ⋄ a.eval ρ) x from e.1) mark (by omega)
    obtain ⟨y,hy,_⟩ := node_unary hx ds
    have z := child1 ds hy mark
    have r' : j+1+a.level ≤ k+1 := by omega
    obtain ⟨f,hf⟩ := ih ga s r' z hi (found_self ga s r' z)
    exact ⟨f,hf.trans (Inside.right _ _)⟩
  | two d a b ih jh =>
    rw [subs,List.mem_cons,List.mem_append] at hi
    rcases hi with rfl|hi
    · exact ⟨self,Inside.refl _⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨_,ds⟩,ga⟩,gb⟩ := g
    rw [level] at room
    have mark := e.2 rfl
    have hx := node_at h.checked (show (m.R.stream m.ind).lookup t
      (m.R.word [d] ⋄ a.eval ρ ⋄ b.eval ρ) x from e.1) mark (by omega)
    obtain ⟨u,v,hu,hv,_⟩ := node_binary hx ds (kind ga s.1)
    obtain ⟨ua,vb⟩ := child2 ds hu hv mark
    have tail := Inside.right (m.R.word [d]) (a.eval ρ ⋄ b.eval ρ)
    rcases hi with hi|hi
    · have r' : j+1+a.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := ih ga s.1 r' ua hi (found_self ga s.1 r' ua)
      exact ⟨f,(hf.trans (Inside.left _ _)).trans tail⟩
    · have r' : j+1+b.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := jh gb s.2 r' vb hi (found_self gb s.2 r' vb)
      exact ⟨f,(hf.trans (Inside.right _ _)).trans tail⟩
  | three d a b c ih jh kh =>
    simp only [subs,List.mem_cons,List.mem_append] at hi
    rcases hi with rfl|hi
    · exact ⟨self,Inside.refl _⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨⟨_,ds⟩,ga⟩,gb⟩,gc⟩ := g
    rw [level] at room
    have mark := e.2 rfl
    have hx := node_at h.checked (show (m.R.stream m.ind).lookup t
      (m.R.word [d] ⋄ (a.eval ρ ⋄ b.eval ρ) ⋄ c.eval ρ) x from e.1) mark (by omega)
    rw [eval,assoc (a.eval ρ)] at mark
    rw [assoc (a.eval ρ)] at hx
    obtain ⟨u,v,w,hu,hv,hw,_⟩ := node_ternary hx ds (kind ga s.1) (kind gb s.2.1)
    obtain ⟨ua,vb,wc⟩ := child3 ds hu hv hw mark
    have tail := Inside.right (m.R.word [d]) ((a.eval ρ ⋄ b.eval ρ) ⋄ c.eval ρ)
    have pair := (Inside.left _ _).trans tail
    rcases hi with (hi|hi)|hi
    · have r' : j+1+a.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := ih ga s.1 r' ua hi (found_self ga s.1 r' ua)
      exact ⟨f,(hf.trans (Inside.left _ _)).trans pair⟩
    · have r' : j+1+b.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := jh gb s.2.1 r' vb hi (found_self gb s.2.1 r' vb)
      exact ⟨f,(hf.trans (Inside.right _ _)).trans pair⟩
    · have r' : j+1+c.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := kh gc s.2.2 r' wc hi (found_self gc s.2.2 r' wc)
      exact ⟨f,(hf.trans (Inside.right _ _)).trans tail⟩


private theorem unwrap_entry (e : Entry h u a x) :
    m.M.le x.scale (power m a.scale (layout W).cost) ∧
    ∃ y, counts.form m y ∧ m.M.le y.scale x.scale ∧ x = m.R.word (headers W) ⋄ y := by
  cases u
  · have hn : Describes W h.cap a x := e
    have le : NameDescriptions.cost W ≤ (layout W).cost :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    exact ⟨m.R.trans hn.out.2.2 (power_le_power a le),NameTemplates.unwrapped hn⟩
  · exact ⟨h.entry_cost e,h.unwrapped e⟩

theorem prepare (W : List Nat) :
    ∃ C, ∀ {m : Model} {k : Nat} {A : Fm} {p t : m.R.Word}
      (h : Data W k A p t) {ρ : Env m} {r : Term}, r.valid → r.flag → r.level ≤ k+1 →
      r.checks ρ → (m.R.stream m.ind).member p (r.eval ρ) →
      ∃ f : Env m, (∀ i, counts.form m (f i)) ∧
        (∀ i, m.M.le (f i).scale (power m (ModelMark.weight m (r.eval ρ)) (C+1))) ∧
        ∀ i ∈ r.subs, hit h ρ f i ∧ m.M.le (i.eval ρ).scale (r.eval ρ).scale ∧
          (i.flag → counts.form m (i.eval ρ)) ∧ (¬i.flag → (i.eval ρ).isName) ∧
          (0 < i.level → (layout W).node counts m h.cap t (i.eval ρ)
            (m.R.word (headers W) ⋄ f i)) := by
  refine ⟨(layout W).cost + 2,?_⟩
  intro m k A p t h ρ r g flagR bound s member
  let S := m.R.stream m.ind
  let a := r.eval ρ
  let C := (layout W).cost + 2
  let size := power m (ModelMark.weight m a) (C+1)
  obtain ⟨x,hx⟩ := h.entry member
  have seen : Seen h 0 r.flag a x := by
    rw [Seen,Entry,if_pos flagR]
    exact ⟨hx,fun _ => counts.markGrammar.tree.marked_root _ _ member⟩
  have chooseOne (i : Term) : ∃ y : m.R.Word,
      counts.form m y ∧ m.M.le y.scale size ∧ (i ∈ r.subs →
      Entry h i.flag (i.eval ρ) (m.R.word (headers W) ⋄ y) ∧
      m.M.le (i.eval ρ).scale a.scale ∧
      (i.flag → counts.form m (i.eval ρ)) ∧ (¬i.flag → (i.eval ρ).isName) ∧
      (0 < i.level → (layout W).node counts m h.cap t (i.eval ρ)
        (m.R.word (headers W) ⋄ y))) := by
    by_cases hi : i ∈ r.subs
    · obtain ⟨⟨hkind,z,e,node⟩,sub⟩ := descend g s (by simpa using bound) seen hi
      obtain ⟨cost,y,hy,le,rfl⟩ := unwrap_entry e
      have big : m.M.le (i.eval ρ).scale (ModelMark.weight m a) :=
        m.R.trans sub.le (Word.left_le_cat_scale m.ind a S.sep)
      have exp : (layout W).cost ≤ C+1 := by unfold C; omega
      have small := m.R.trans le (m.R.trans cost (m.R.trans (power_le_power _ exp)
        (power_mono big _)))
      refine ⟨y,hy,small,fun _ => ⟨e,sub.le,?_,?_,node⟩⟩
      · intro yes; rwa [Kind,if_pos yes] at hkind
      · intro no; rwa [Kind,if_neg no] at hkind
    · let D : Fm := Form.eq 0 0
      have low : m.M.le (m.R.emb 16) (ModelMark.weight m a) :=
        Word.right_le_cat_scale m.ind a S.sep
      have len : (word D).length ≤ C+1 := by
        change 3 ≤ (layout W).cost + 2 + 1
        omega
      exact ⟨_,counts.form_word D,m.R.trans (Stable.lit_bound low _)
        (power_le_power (a ⋄ S.sep) len),fun e => (hi e).elim⟩
  exact ⟨fun i => (chooseOne i).choose,fun i => (chooseOne i).choose_spec.1,
    fun i => (chooseOne i).choose_spec.2.1,fun i => (chooseOne i).choose_spec.2.2⟩

end SIT.AxiomFrame.Term
