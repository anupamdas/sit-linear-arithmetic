import SIT.FragNodePass
import SIT.FragCalcNameLayout
import SIT.FragNodeBuild

/-!
# The literal unshared description table

The mark depth d is the original inspection radius. The larger depth
pays for all copied guards, their children and possible unused keys.
Only the guard-aware mark, never the larger slot set, instructs a row
to use the constructor. Other keys receive the single fixed fallback.
-/
namespace SIT.FragNode.Pass
open FragTable FragBuss FragDef FragLengthGraph FragCheck FragScan
open FragScan.Grammar (tallies)
open Words
noncomputable section
variable {m : Model} {Γ : Ctx m.D} {W : List Nat} {d : Nat}
  {n : m.D} {p t a b : m.R.Word}

abbrev tree := tallies.grammar.tree
def depth (d : Nat) := d + Marking.guardHeight lengthF + 8
def cost (W : List Nat) := (layout W).cost (Names.cost W)

def row (W : List Nat) (d : Nat) (m : Model) (n : m.D) (p t a b : m.R.Word) :=
  ((GuardMark.marked lengthF p n d a ∧ (layout W).node (Names.graph W m) t a b) ∨
    (¬ GuardMark.marked lengthF p n d a ∧ b = m.R.word (word (layout W).fallback))) ∧
    m.M.le b.scale (power m a.scale (cost W))

theorem node_before (h : m.stream.checked (row W d m n p) t)
    (hr : m.stream.row t u a b) (hm : GuardMark.marked lengthF p n d a) :
    (layout W).node (Names.graph W m) u a b :=
  ((h.2.2 u a b hr).1.resolve_right (fun hn => hn.1 hm)).2

theorem stored_bound (h : m.stream.checked (row W d m n p) t)
    (l : m.stream.lookup t a b) : m.M.le b.scale (power m a.scale (cost W)) := by
  obtain ⟨u,hu⟩ := l
  exact (h.2.2 u a b hu).2

theorem row_def (W : List Nat) (d : Nat) {n : Fn Γ} {p t a b : WFn m.h Γ}
    (hn : Num m.O Γ n) (hp : WNum m.h Γ p) (ht : WNum m.h Γ t)
    (ha : WNum m.h Γ a) (hb : WNum m.h Γ b) :
    Both m.O Γ (fun x => row W d m (n x) (p x) (t x) (a x) (b x)) := by
  have u := GuardMark.marked_def lengthF hn hp ha d
  have v := (layout W).node_def (N := Names.graph W m) (fun x y => Names.graph_def W x y) ht ha hb
  exact ((u.and v).or (u.neg.and (hb.eq (WNum.word m.h Γ (word (layout W).fallback))))).and
    (hb.scale.le (ha.scale.power m.h (cost W)))

theorem name_bound (m : Model) (W : List Nat) :
    Layout.NameBound m (Names.graph W m) (Names.cost W) := by
  intro v hv
  obtain ⟨z,hz⟩ := Names.graph_total W hv
  exact ⟨z,hz,(Names.graph_out hz).2.2⟩

theorem build_row (h : m.stream.checked (row W d m n p) t)
    (hf : tallies.form m a) (ready : Ready tree (depth d) m n p a t) :
    ∃ b, m.stream.entry b ∧ row W d m n p t a b := by
  by_cases hm : GuardMark.marked lengthF p n d a
  · have access := ready (GuardMark.subset hm)
    have g (j : Bool) (c : m.R.Word) (hc : tree.child m n j a c) :
        (layout W).Ready (Names.cost W) t c := by
      obtain ⟨b,hb⟩ := access j c hc
      exact ⟨FragScan.Grammar.Tallies.child_form hc,b,hb,stored_bound h hb⟩
    obtain ⟨b,hb,eb,le⟩ := (layout W).build (name_bound m W) n hf g
    exact ⟨b,eb,Or.inl ⟨hm,hb⟩,le⟩
  · obtain ⟨eb,le⟩ := (layout W).build_default (Names.cost W) hf
    exact ⟨_,eb,Or.inr ⟨hm,rfl⟩,le⟩
end
end SIT.FragNode.Pass
