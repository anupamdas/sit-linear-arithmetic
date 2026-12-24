import SIT.FragAxiomKnown
import SIT.FragModalMatches

/-! # Obtaining all displayed axiom terms from a checked table -/
namespace SIT.FragAxiom.Term
open FragBuss FragNode FragNode.Pass FragPositive FragScan Words
open FragNode.Layout (Kind node_unary node_binary node_ternary input_form)
open FragScan.Grammar (tallies slots formTags Args Tallies)
open FragTable.Grammar (imp_child iff_child neg_child all_child bd_child)
open FragName.Templates (headers)
noncomputable section
variable {D : Type} {R : Ops D} {l : Nat} {H : R.Models l} {hi : 1 ≤ l}
  {W : List Nat} {k j : Nat} {n : D} {p t : H.ring.Word}
  {h : Full W k (m := words H hi) n p t}
  {x y z a b c : H.ring.Word} {d : Tok} {u v w : Bool}
  {ρ : Env (concrete H hi)} {r i : Term}
local notation "M" => words H hi

theorem kind (g : r.valid) (s : r.checks ρ) : Kind (M) r.flag (r.eval ρ) := by
  induction r with
  | name | arg => exact s
  | matrix => exact s.1
  | lit i => exact FragWord.Word.var_name (M).ind (M).R i
  | one d a ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨hd,e⟩,ga⟩ := g
    apply (Tallies.tag_form_iff (T := tallies) (m := M) d hd).mpr
    rw [e]
    exact Args.single (ih ga s)
  | two d a b ih jh =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨hd,e⟩,ga⟩,gb⟩ := g
    apply (Tallies.tag_form_iff (T := tallies) (m := M) d hd).mpr
    rw [e]
    exact Args.pair (ih ga s.1) (jh gb s.2)
  | three d a b c ih jh kh =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨⟨hd,e⟩,ga⟩,gb⟩,gc⟩ := g
    apply (Tallies.tag_form_iff (T := tallies) (m := M) d hd).mpr
    rw [e,FragWord.Word.cat_assoc]
    exact Args.triple (ih ga s.1) (jh gb s.2.1) (kh gc s.2.2)

private abbrev Mark (_h : Full W k (m := (M)) n p t) (j : Nat) (a : (M).R.Word) :=
  tree.marked (M) n p j a

private abbrev Input (_h : Full W k (m := (M)) n p t) (u : Bool) (a x : (M).R.Word) :=
  Layout.input (Names.graph W (M)) t u a x

private def Entry (_h : Full W k (m := (M)) n p t) (u : Bool) (a x : (M).R.Word) :=
  if u then (M).stream.lookup t a x else Names.graph W (M) a x

private def Seen (h : Full W k (m := (M)) n p t) (j : Nat) (u : Bool) (a x : (M).R.Word) :=
  Entry h u a x ∧ (u → Mark h j a)

private theorem name_seen (e : Input h false a x) : Seen h j false a x :=
  ⟨e,by simp⟩

private theorem child1 (e : slots d = [u]) (ha : Input h u a x)
    (mark : Mark h j ((M).R.word [d] ⋄ a)) : Seen h (j+1) u a x := by
  cases d <;> simp [slots] at e <;> subst u
  · exact name_seen ha
  · exact ⟨(input_form ha).2,fun _ =>
      FragTable.Tree.marked_child mark (neg_child (input_form ha).1)⟩

private theorem child2 (e : slots d = [u,v]) (ha : Input h u a x) (hb : Input h v b y)
    (mark : Mark h j ((M).R.word [d] ⋄ a ⋄ b)) :
    Seen h (j+1) u a x ∧ Seen h (j+1) v b y := by
  cases d <;> simp [slots] at e <;> obtain ⟨rfl,rfl⟩ := e
  all_goals try exact ⟨name_seen ha,name_seen hb⟩
  case imp =>
    have child := imp_child (F := tallies.grammar) (m := M) (t := n) (input_form ha).1 (input_form hb).1
    exact ⟨⟨(input_form ha).2,fun _ => FragTable.Tree.marked_child mark (child false)⟩,
      (input_form hb).2,fun _ => FragTable.Tree.marked_child mark (child true)⟩
  case iff =>
    have child := iff_child (F := tallies.grammar) (m := M) (t := n) (input_form ha).1 (input_form hb).1
    exact ⟨⟨(input_form ha).2,fun _ => FragTable.Tree.marked_child mark (child false)⟩,
      (input_form hb).2,fun _ => FragTable.Tree.marked_child mark (child true)⟩
  case all =>
    exact ⟨name_seen ha,(input_form hb).2,fun _ => FragTable.Tree.marked_child mark
      (all_child (Names.graph_out (show Names.graph W (M) a x from ha)).1 (input_form hb).1)⟩

private theorem child3 (e : slots d = [u,v,w]) (ha : Input h u a x) (hb : Input h v b y)
    (hc : Input h w c z) (mark : Mark h j ((M).R.word [d] ⋄ a ⋄ b ⋄ c)) :
    Seen h (j+1) u a x ∧ Seen h (j+1) v b y ∧ Seen h (j+1) w c z := by
  cases d <;> simp [slots] at e <;> obtain ⟨rfl,rfl,rfl⟩ := e
  all_goals try exact ⟨name_seen ha,name_seen hb,name_seen hc⟩
  exact ⟨name_seen ha,name_seen hb,(input_form hc).2,fun _ =>
    FragTable.Tree.marked_child mark (bd_child (Names.graph_out (show Names.graph W (M) a x from ha)).1
      (Names.graph_out (show Names.graph W (M) b y from hb)).1 (input_form hc).1)⟩


private def Found (h : Full W k (m := (M)) n p t) (ρ : Env (concrete H hi)) (i : Term) :=
  Kind (M) i.flag (i.eval ρ) ∧ ∃ x, Entry h i.flag (i.eval ρ) x ∧
    (0 < i.level → (layout W).node (Names.graph W (M)) t (i.eval ρ) x)

private theorem found_self (g : r.valid) (s : r.checks ρ)
    (room : j + r.level ≤ k+1) (e : Seen h j r.flag (r.eval ρ) x) :
    Found h ρ r := by
  refine ⟨kind g s,x,e.1,?_⟩
  intro pos
  have hf : r.flag := by cases r <;> simp_all only [level,flag,Nat.lt_irrefl]
  have ent := e.1
  rw [Entry,if_pos hf] at ent
  exact node_at h.1 ent (.inl (FragTable.Tree.marked_mono (e.2 hf) (by omega)))

private theorem descend (g : r.valid) (s : r.checks ρ)
    (room : j + r.level ≤ k+1) (e : Seen h j r.flag (r.eval ρ) x)
    (hr : i ∈ r.subs) : Found h ρ i ∧ Inside (m := M) (i.eval ρ) (r.eval ρ) := by
  have self := found_self g s room e
  induction r generalizing j x with
  | name | lit | arg | matrix =>
    simp only [subs,List.mem_singleton] at hr
    subst i
    exact ⟨self,Inside.refl (m := M) _⟩
  | one d a ih =>
    rw [subs,List.mem_cons] at hr
    rcases hr with rfl|hr
    · exact ⟨self,Inside.refl (m := M) _⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨_,ds⟩,ga⟩ := g
    rw [level] at room
    have mark := e.2 rfl
    have hx := node_at h.1 (show (M).stream.lookup t
      ((M).R.word [d] ⋄ a.eval ρ) x from e.1) (.inl (FragTable.Tree.marked_mono mark (by omega)))
    obtain ⟨y,hy,_⟩ := node_unary hx ds
    have z := child1 ds hy mark
    have r' : j+1+a.level ≤ k+1 := by omega
    obtain ⟨f,hf⟩ := ih ga s r' z hr (found_self ga s r' z)
    exact ⟨f,hf.trans (Inside.right (m := M) _ _)⟩
  | two d a b ih jh =>
    rw [subs,List.mem_cons,List.mem_append] at hr
    rcases hr with rfl|hr
    · exact ⟨self,Inside.refl (m := M) _⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨_,ds⟩,ga⟩,gb⟩ := g
    rw [level] at room
    have mark := e.2 rfl
    have hx := node_at h.1 (show (M).stream.lookup t
      ((M).R.word [d] ⋄ a.eval ρ ⋄ b.eval ρ) x from e.1) (.inl (FragTable.Tree.marked_mono mark (by omega)))
    obtain ⟨u,v,hu,hv,_⟩ := node_binary (fun g => (Names.graph_out g).1) hx ds (kind ga s.1)
    obtain ⟨ua,vb⟩ := child2 ds hu hv mark
    have tail := Inside.right (m := M) ((M).R.word [d]) (a.eval ρ ⋄ b.eval ρ)
    rcases hr with hr|hr
    · have r' : j+1+a.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := ih ga s.1 r' ua hr (found_self ga s.1 r' ua)
      exact ⟨f,(hf.trans (Inside.left (m := M) _ _)).trans tail⟩
    · have r' : j+1+b.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := jh gb s.2 r' vb hr (found_self gb s.2 r' vb)
      exact ⟨f,(hf.trans (Inside.right (m := M) _ _)).trans tail⟩
  | three d a b c ih jh kh =>
    simp only [subs,List.mem_cons,List.mem_append] at hr
    rcases hr with rfl|hr
    · exact ⟨self,Inside.refl (m := M) _⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨⟨_,ds⟩,ga⟩,gb⟩,gc⟩ := g
    rw [level] at room
    have mark := e.2 rfl
    have hx := node_at h.1 (show (M).stream.lookup t
      ((M).R.word [d] ⋄ (a.eval ρ ⋄ b.eval ρ) ⋄ c.eval ρ) x from e.1) (.inl (FragTable.Tree.marked_mono mark (by omega)))
    rw [eval,FragWord.Word.cat_assoc _ (a.eval ρ)] at mark
    rw [assoc (m := M) (a.eval ρ)] at hx
    obtain ⟨u,v,w,hu,hv,hw,_⟩ := node_ternary (fun g => (Names.graph_out g).1) hx ds (kind ga s.1) (kind gb s.2.1)
    obtain ⟨ua,vb,wc⟩ := child3 ds hu hv hw mark
    have tail := Inside.right (m := M) ((M).R.word [d]) ((a.eval ρ ⋄ b.eval ρ) ⋄ c.eval ρ)
    have pair := (Inside.left (m := M) _ _).trans tail
    rcases hr with (hr|hr)|hr
    · have r' : j+1+a.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := ih ga s.1 r' ua hr (found_self ga s.1 r' ua)
      exact ⟨f,(hf.trans (Inside.left (m := M) _ _)).trans pair⟩
    · have r' : j+1+b.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := jh gb s.2.1 r' vb hr (found_self gb s.2.1 r' vb)
      exact ⟨f,(hf.trans (Inside.right (m := M) _ _)).trans pair⟩
    · have r' : j+1+c.level ≤ k+1 := by omega
      obtain ⟨f,hf⟩ := kh gc s.2.2 r' wc hr (found_self gc s.2.2 r' wc)
      exact ⟨f,(hf.trans (Inside.right (m := M) _ _)).trans tail⟩



open FragNode.Names (bundle)
open FragModal (power power_mono)
open FragModal.Replay (power_le_power weight stream)

private theorem unwrap_entry (e : Entry h u a x) :
    R.le x.scale (power H.ring a.scale (cost W)) ∧ Wrapped W (m := M) x := by
  cases u
  · have hn : Names.graph W (M) a x := e
    have le : Names.cost W ≤ cost W :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    refine ⟨H.ring.trans (Names.graph_out hn).2.2.2
      (power_le_power (m := bundle H hi) a le),?_⟩
    obtain ⟨y,hy,eq⟩ := hn
    exact ⟨y,(FragName.Templates.Describes.out hy).2.1.1,eq⟩
  · exact ⟨stored_bound h.1 e,stored_wrap h.1 e⟩

theorem prepare (hi : 1 ≤ l) (W : List Nat) :
    ∃ C, ∀ {D : Type} {R : Ops D} (H : R.Models l) {k : Nat} {n : D} {p t : H.ring.Word}
      (h : Full W k (m := words H hi) n p t) {ρ : Env (concrete H hi)} {r : Term},
      r.valid → r.flag → r.level ≤ k+1 → r.checks ρ → (stream H hi).member p (r.eval ρ) →
      ∃ f : Env (concrete H hi), (∀ j, tallies.form (words H hi) (f j)) ∧
        (∀ j, R.le (f j).scale (power H.ring (FragModal.Replay.weight (bundle H hi) (r.eval ρ)) (C+1))) ∧
        ∀ j ∈ r.subs, Known h ρ f j ∧ R.le (j.eval ρ).scale (FragModal.Replay.weight (bundle H hi) (r.eval ρ)) := by
  refine ⟨cost W + 2,?_⟩
  intro D R H k n p t h ρ r g flagR bound s member
  let m := words H hi
  let a := r.eval ρ
  let C := cost W + 2
  let size := power H.ring (FragModal.Replay.weight (bundle H hi) a) (C+1)
  have seen : Seen h 0 r.flag a (FragModal.Replay.value m.stream t a) := by
    rw [Seen,Entry,if_pos flagR]
    exact ⟨h.access member,fun _ => tree.marked_root _ _ member⟩
  have chooseOne (i : Term) : ∃ y : H.ring.Word,
      tallies.form m y ∧ R.le y.scale size ∧ (i ∈ r.subs →
      (Entry h i.flag (i.eval ρ) (m.R.word (headers W) ⋄ y) ∧
      (i.flag → tallies.form m (i.eval ρ)) ∧ (¬i.flag → (i.eval ρ).isName) ∧
      (0 < i.level → (layout W).node (Names.graph W m) t (i.eval ρ)
        (m.R.word (headers W) ⋄ y))) ∧ R.le (i.eval ρ).scale (FragModal.Replay.weight (bundle H hi) a)) := by
    by_cases hr : i ∈ r.subs
    · obtain ⟨⟨hkind,z,e,node⟩,sub⟩ := descend g s (by simpa using bound) seen hr
      obtain ⟨lz,y,hy,rfl⟩ := unwrap_entry e
      have big : R.le (i.eval ρ).scale (FragModal.Replay.weight (bundle H hi) a) :=
        H.ring.trans sub.le (FragWord.Word.left_le_cat_scale m.ind.laws a m.stream.sep)
      have exp : cost W ≤ C+1 := by unfold C; omega
      have le := FragWord.Word.right_le_cat_scale m.ind (m.R.word (headers W)) y
      have small := H.ring.trans le (H.ring.trans lz (H.ring.trans
        (power_le_power (m := bundle H hi) (i.eval ρ) exp)
        (power_mono (R := H.ring) big _)))
      refine ⟨y,hy,small,fun _ => ⟨⟨e,?_,?_,node⟩,big⟩⟩
      · intro yes; rwa [Kind,if_pos yes] at hkind
      · intro no; rwa [Kind,if_neg no] at hkind
    · let B : Fm := Form.eq 0 0
      have low : R.le (m.R.emb 16) (FragModal.Replay.weight (bundle H hi) a) :=
        FragWord.Word.right_le_cat_scale m.ind.laws a m.stream.sep
      have len : (word B).length ≤ C+1 := by
        change 3 ≤ cost W + 2 + 1
        omega
      exact ⟨_,tallies.form_word B,H.ring.trans (FragModal.Model.lit_bound (m := bundle H hi) low _)
        (power_le_power (m := bundle H hi) (m.stream.cat a m.stream.sep) len),fun e => (hr e).elim⟩
  exact ⟨fun i => (chooseOne i).choose,fun i => (chooseOne i).choose_spec.1,
    fun i => (chooseOne i).choose_spec.2.1,fun i => (chooseOne i).choose_spec.2.2⟩

end
end SIT.FragAxiom.Term
