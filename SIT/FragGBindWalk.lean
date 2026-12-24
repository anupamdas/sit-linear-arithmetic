import SIT.FragGBindReadBase
import SIT.FragGBindKind

/-! # Reading the guarded constructor equations from the verified table -/
namespace SIT.FragNode.GBind
open FragScan FragScan.Grammar FragLengthGraph Words FragCheck Pass Layout
open FragTable (Model)
open FragTable.Grammar (imp_child iff_child neg_child all_child bd_child)
noncomputable section
variable {m : Model} {p t a b c y : m.R.Word} {W : List Nat} {d : Nat} {n : m.D}
  {j l k : Bool} {f : Tok}

def Protected (p : m.R.Word) (n : m.D) (d : Nat) (j : Bool) (a : m.R.Word) :=
  j = true → ∀ {s x}, tree.reach m n s a x → GuardMark.marked lengthF p n d x

theorem Protected.next {i : Bool} (h : Protected p n d true a)
    (child : tree.child m n i a b) : Protected p n d true b :=
  fun _ {s _} h' => h rfl (s := i::s) ⟨_,child,h'⟩

theorem Protected.name : Protected p n d false a := fun e => by contradiction

theorem Protected.one (h : Protected p n d true (m.R.word [f] ⋄ a))
    (sl : slots f = [j]) (ha : Kind m j a) : Protected p n d j a := by
  cases f <;> simp [slots] at sl
  all_goals subst j
  · exact .name
  · exact h.next (neg_child ha)

theorem Protected.two (h : Protected p n d true (m.R.word [f] ⋄ a ⋄ b))
    (sl : slots f = [j,l]) (ha : Kind m j a) (hb : Kind m l b) :
    Protected p n d j a ∧ Protected p n d l b := by
  cases f <;> simp [slots] at sl
  all_goals obtain ⟨rfl,rfl⟩ := sl
  all_goals first
    | exact ⟨.name,.name⟩
    | exact ⟨h.next (imp_child ha hb false),h.next (imp_child ha hb true)⟩
    | exact ⟨h.next (iff_child ha hb false),h.next (iff_child ha hb true)⟩
    | exact ⟨.name,h.next (all_child ha hb)⟩

theorem Protected.three (h : Protected p n d true (m.R.word [f] ⋄ a ⋄ b ⋄ c))
    (sl : slots f = [j,l,k]) (ha : Kind m j a) (hb : Kind m l b) (hc : Kind m k c) :
    Protected p n d j a ∧ Protected p n d l b ∧ Protected p n d k c := by
  cases f <;> simp [slots] at sl
  all_goals obtain ⟨rfl,rfl,rfl⟩ := sl
  all_goals first
    | exact ⟨.name,.name,.name⟩
    | exact ⟨.name,.name,h.next (bd_child ha hb hc)⟩

theorem Protected.fixed {B : Fm} (h : Protected p n d true (m.R.word (word B)))
    (ht : m.stream.checked (row W d m n p) t)
    (l : m.stream.lookup t (m.R.word (word B)) y) :
    y = m.R.word (word (desc W B)) := by
  let S := m.stream
  let u := m.R.word (word B)
  have c : S.clean u := (tallies.form_word _).1.1.clean
  have line : S.member (S.push S.empty u) u := ⟨_,S.push_seg (Or.inl rfl) c⟩
  apply FragNode.read_standard (N := Names.graph W m)
    (fun e => (Names.graph_out e).1) (fun e => Names.graph_standard e)
    (k := Marking.height B) _ B (tree.marked_root n 0 line) (by omega) l
  rintro a b ⟨s,_,r,x,seg,reach⟩ lookup
  have ex := (S.member_snoc_iff (Or.inl rfl) c).mp ⟨r,seg⟩
  rcases ex with ⟨_,e⟩|rfl
  · exact (S.no_segment_empty e).elim
  exact node_at ht lookup (h rfl reach)


def Selects (W : List Nat) (t : m.R.Word) (ρ : Nat → m.R.Word) (u : m.R.Word)
    (z : P → m.R.Word) :=
  ∀ {s : Tree} {j : Bool} {v}, s.wf j = true → m.M.le (s.eval ρ).scale u.scale →
    input (Names.graph W m) t j (s.eval ρ) v → z (key s) = v

theorem left {u : m.R.Word} (h : m.M.le (a ⋄ b).scale u.scale) : m.M.le a.scale u.scale :=
  m.R.trans (FragWord.Word.left_le_cat_scale m.ind _ _) h

theorem right {u : m.R.Word} (h : m.M.le (a ⋄ b).scale u.scale) : m.M.le b.scale u.scale :=
  m.R.trans (FragWord.Word.right_le_cat_scale m.ind _ _) h

set_option maxHeartbeats 1400000 in
theorem Selects.walk {z : P → m.R.Word} {ρ : Nat → m.R.Word} {u : m.R.Word}
    (pick : Selects W t ρ u z) (ht : m.stream.checked (row W d m n p) t)
    {tr : Tree} (wf : tr.wf j = true) (names : ∀ k ∈ tr.used, (ρ k).isName)
    (cover : Protected p n d j (tr.eval ρ))
    (le : m.M.le (tr.eval ρ).scale u.scale)
    (read : input (Names.graph W m) t j (tr.eval ρ) y) :
    ∀ s ∈ tr.nodes, Reads W ρ z s := by
  have snd : NameSound m (Names.graph W m) := fun e => (Names.graph_out e).1
  induction tr generalizing j y with
  | input i =>
    have eq := pick wf le read
    simp [Tree.wf] at wf
    subst j
    simp only [Tree.nodes,List.mem_singleton,forall_eq,Reads,eq]
    exact read
  | lit i =>
    have eq := pick wf le read
    simp [Tree.wf] at wf
    subst j
    simp only [Tree.nodes,List.mem_singleton,forall_eq,Reads,eq]
    exact read
  | fixed =>
    have eq := pick wf le read
    simp [Tree.wf] at wf
    subst j
    simp only [Tree.nodes,List.mem_singleton,forall_eq,Reads,eq]
    exact cover.fixed ht (input_form read).2
  | one f a ih =>
    have eq := pick wf le read
    obtain ⟨rfl,_,l,sl,wa⟩ := Tree.wf_one wf
    have node := node_at ht (input_form read).2 (cover rfl (s := []) rfl)
    obtain ⟨v,hv,ey⟩ := node_unary node sl
    have la := right (a := m.R.word [f]) (b := a.eval ρ) le
    simp only [Tree.nodes,List.forall_mem_cons]
    refine ⟨?_,ih wa names (cover.one sl (Tree.kind wa names)) la hv⟩
    exact ⟨by rw [sl]; rfl,by rw [eq,pick wa la hv,ey]⟩
  | two f a b ia ib =>
    have eq := pick wf le read
    obtain ⟨rfl,_,l,r,sl,wa,wb⟩ := Tree.wf_two wf
    have na k hk := names k (List.mem_append_left b.used hk)
    have nb k hk := names k (List.mem_append_right a.used hk)
    have ka := Tree.kind wa na
    have kb := Tree.kind wb nb
    have node := node_at ht (input_form read).2 (cover rfl (s := []) rfl)
    obtain ⟨v,w,hv,hw,ey⟩ := node_binary snd node sl ka
    have lab := right (a := m.R.word [f]) (b := a.eval ρ ⋄ b.eval ρ) le
    obtain ⟨pa,pb⟩ := cover.two sl ka kb
    simp only [Tree.nodes,List.forall_mem_cons,List.forall_mem_append]
    refine ⟨?_,ia wa na pa (left lab) hv,ib wb nb pb (right lab) hw⟩
    exact ⟨by rw [sl]; rfl,by rw [eq,pick wa (left lab) hv,pick wb (right lab) hw,ey]⟩
  | three f a b c ia ib ic =>
    have eq := pick wf le read
    obtain ⟨rfl,_,l,r,s,sl,wa,wb,wc⟩ := Tree.wf_three wf
    have na k hk := names k (List.mem_append_left c.used (List.mem_append_left b.used hk))
    have nb k hk := names k (List.mem_append_left c.used (List.mem_append_right a.used hk))
    have nc k hk := names k (List.mem_append_right (a.used ++ b.used) hk)
    have ka := Tree.kind wa na
    have kb := Tree.kind wb nb
    have kc := Tree.kind wc nc
    have node := node_at ht (input_form read).2 (cover rfl (s := []) rfl)
    obtain ⟨v,w,x,hv,hw,hx,ey⟩ := node_ternary snd node sl ka kb
    have labc := right (a := m.R.word [f]) (b := a.eval ρ ⋄ b.eval ρ ⋄ c.eval ρ) le
    have lbc := right labc
    obtain ⟨pa,pb,pc⟩ := cover.three sl ka kb kc
    simp only [Tree.nodes,List.forall_mem_cons,List.forall_mem_append]
    refine ⟨?_,⟨ia wa na pa (left labc) hv,ib wb nb pb (left lbc) hw⟩,ic wc nc pc (right lbc) hx⟩
    exact ⟨by rw [sl]; rfl,
      by rw [eq,pick wa (left labc) hv,pick wb (left lbc) hw,pick wc (right lbc) hx,ey]⟩

end
end SIT.FragNode.GBind
