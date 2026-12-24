import SIT.FragGBindRead
import SIT.FragGBindWalk

/-!
# A single coherent assignment for all guard premises

Repeated keys are resolved by uniqueness of the actual lookup or name
graph. Keys not consumed by the pattern can reuse the binder value.
The finite recursion is on the standard template, not its model words.
-/
namespace SIT.FragNode.GBind
open FragScan FragScan.Grammar FragLengthGraph Words FragCheck Pass Layout
open FragTable (Model power)
noncomputable section
variable {m : Model} {p t a b c y u v w : m.R.Word} {W : List Nat} {d : Nat} {n : m.D}
  {j l : Bool} {tr : Tree} {ρ : Nat → m.R.Word}

def Small (W : List Nat) (a y : m.R.Word) :=
  Wrapped W y ∧ m.M.le y.scale (power m a.scale (Pass.cost W))

theorem from_name (h : Names.graph W m a y) (le : m.M.le a.scale b.scale) :
    Small W b y := by
  refine ⟨?_,m.R.trans (Names.graph_out h).2.2.2
    (m.R.trans (FragTable.power_mono le _) ?_)⟩
  · obtain ⟨x,hx,rfl⟩ := h
    exact ⟨x,(FragName.Templates.Describes.out hx).2.1.1,rfl⟩
  · exact FragModal.Replay.power_le_power (m := m.h.toGraphModel) b
      (by unfold Pass.cost Layout.cost; omega)

theorem from_lookup (ht : m.stream.checked (row W d m n p) t)
    (h : m.stream.lookup t a y) (le : m.M.le a.scale b.scale) : Small W b y :=
  ⟨stored_wrap ht h,m.R.trans (stored_bound ht h) (FragTable.power_mono le _)⟩

theorem Tree.sort_unique (ha : tr.wf j = true) (hb : tr.wf l = true) : j = l := by
  cases tr with
  | one => exact (Tree.wf_one ha).1.trans (Tree.wf_one hb).1.symm
  | two => exact (Tree.wf_two ha).1.trans (Tree.wf_two hb).1.symm
  | three => exact (Tree.wf_three ha).1.trans (Tree.wf_three hb).1.symm
  | _ => simp [Tree.wf] at ha hb; exact ha.trans hb.symm

theorem Tree.input_node {i : Nat} (h : i ∈ tr.used) : Tree.input i ∈ tr.nodes := by
  induction tr with
  | input | lit | fixed => simp_all [Tree.used,Tree.nodes]
  | one d a ih => exact List.mem_cons_of_mem _ (ih h)
  | two d a b ia ib =>
    rcases List.mem_append.mp h with ha|hb
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ia ha))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ib hb))
  | three d a b c ia ib ic =>
    rcases List.mem_append.mp h with hab|hc
    · rcases List.mem_append.mp hab with ha|hb
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (ia ha)))
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (ib hb)))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ic hc))

theorem choose_key (ht : m.stream.checked (row W d m n p) t)
    {root : m.R.Word} (fallback : Small W root y) (ρ : Nat → m.R.Word) (s : Tree) :
    ∃ z, Small W root z ∧ ∀ {j : Bool} {v}, s.wf j = true →
      m.M.le (s.eval ρ).scale root.scale →
      input (Names.graph W m) t j (s.eval ρ) v → z = v := by
  by_cases ready : ∃ j v, s.wf j = true ∧ m.M.le (s.eval ρ).scale root.scale ∧
      input (Names.graph W m) t j (s.eval ρ) v
  · obtain ⟨k,w,wf,le,h⟩ := ready
    refine ⟨w,?_,?_⟩
    · cases k
      · exact from_name h le
      · exact from_lookup ht (input_form h).2 le
    · intro j v wj _ g
      obtain rfl := Tree.sort_unique wf wj
      cases k
      · exact Names.graph_unique h g
      · obtain ⟨r,hr⟩ := (input_form h).2
        obtain ⟨s,hs⟩ := (input_form g).2
        exact (ht.2.1 r s _ _ _ hr hs).2
  · exact ⟨y,fallback,fun {j v} wf le h => (ready ⟨j,v,wf,le,h⟩).elim⟩

theorem collect (ht : m.stream.checked (row W d m n p) t)
    (he : tr ∈ patterns) (valid : Valid tr ρ) (hu : Names.graph W m (ρ 0) u)
    (hv : m.stream.lookup t (tr.eval ρ) v) (hw : m.stream.lookup t a w)
    (marked : ∀ {s g}, tree.reach m n s (tr.eval ρ) g → GuardMark.marked lengthF p n d g)
    (ly : m.stream.lookup t (m.R.word [.imp] ⋄ tr.eval ρ ⋄ a) (pair W .imp v w)) :
    ∃ z, Read W t ρ a tr z ∧ z binderKey = u ∧ z (key tr) = v ∧
      z body = w ∧ z tailKey = pair W .imp v w := by
  let tail := m.R.word [.imp] ⋄ tr.eval ρ ⋄ a
  let root := m.R.word [.all] ⋄ ρ 0 ⋄ tail
  have base : m.M.le (m.R.word [.all] ⋄ ρ 0 ⋄ tail).scale root.scale := m.R.refl _
  have lx := left (right base)
  have lt := right (right base)
  have lg : m.M.le (tr.eval ρ).scale root.scale := left (right lt)
  have la : m.M.le a.scale root.scale := right (right lt)
  have fallback := from_name hu lx
  let pick := choose_key ht fallback ρ
  let z : P → m.R.Word
    | none => w
    | some none => pair W .imp v w
    | some (some s) => Classical.choose (pick s)
  have selected : Selects W t ρ root z :=
    fun {s} => (Classical.choose_spec (pick s)).2
  have names k hk := (valid.active (j := k) hk).1
  have eq : z binderKey = u := selected (s := .input 0) (j := false) rfl lx hu
  have read : input (Names.graph W m) t true (tr.eval ρ) v := ⟨Tree.kind (wf he) names,hv⟩
  have ev := selected (wf he) lg read
  have all := selected.walk ht (wf he) names (fun _ => marked) lg read
  refine ⟨z,⟨eq.symm ▸ hu,hw,ly,?_,all,?_,?_⟩,eq,ev,rfl,rfl⟩
  · rw [ev]
    rfl
  · intro j hj
    exact all _ (Tree.input_node hj)
  · rintro (_|(_|s))
    · exact from_lookup ht hw la
    · exact from_lookup ht ly lt
    · exact (Classical.choose_spec (pick s)).1

end
end SIT.FragNode.GBind
