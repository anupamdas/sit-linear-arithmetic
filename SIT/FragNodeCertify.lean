import SIT.FragNodeBare
import SIT.FragNodeItems
import SIT.FragNodeExact
import SIT.FragNodePrinted

/-!
# Coupling the description table to its certificate proof

The remaining marked-constructor task is stated for a single request.
The proof below pays for the complete list, treats every omitted node,
establishes the first-level definition of the whole invariant and
constructs both bounded output words.
-/
namespace SIT.FragNode.Pass
open FragTable FragDef FragBuss FragCheck FragLengthGraph FragPresentation
open FragScan.Grammar (tallies)
open FragPositive (words)
open Words
noncomputable section

variable {m : Model} {i C d : Nat} {W : List Nat} {a b p t q : m.R.Word} {n : m.D}

/-- Each constructor emits one selected certificate given the already
certified entries. The target entry is printed with its actual header
and one literal copy of each immediate input. -/
def Produce (i C : Nat) (W : List Nat) (d : Nat) (m : Model) (n : m.D) (p : m.R.Word) :=
  ∀ (t q a b : m.R.Word), m.stream.checked (row W d m n p) t →
    invariant i t q → tallies.form m a → GuardMark.marked lengthF p n d a →
    (layout W).node (Names.graph W m) t a b →
    ∀ r ∈ requests i, needed i a r → Gives i C q a b r

def Defaults (i C : Nat) (W : List Nat) (m : Model) :=
  ∀ {a q : m.R.Word}, good i q → ∀ r ∈ requests i,
    Gives i C q a (m.R.word (word (layout W).fallback)) r

def spec (i : Nat) (W : List Nat) (d : Nat) : Spec where
  row := row W d
  aux _ _ _ t q := invariant i t q

def rowRate (i C : Nat) (W : List Nat) := max (cost W) (C * (requests i).length)

theorem certified.extend {u : m.R.Word} (h : certified i t q) (e : FragScan.Pref q u) :
    certified i t u := fun r a b hr => (h r a b hr).extend e

theorem Produce.raise (h : Produce i C W d m n p) {E : Nat} (e : C ≤ E) :
    Produce i E W d m n p :=
  fun t q a b checked inv hf ha node r hr need =>
    (h t q a b checked inv hf ha node r hr need).raise e

theorem Produce.step (f : Produce i C W d m n p) (base : Defaults i C W m)
    (src : good i p) :
    LocalStep tree (depth d) (rowRate i C W) (spec i W d) m n p := by
  intro a t q mark state ready
  have hf := marked_form src mark
  have ht : m.stream.checked (row W d m n p) t := state.1
  have hq : invariant i t q := state.2.2.2
  obtain ⟨b,eb,hb⟩ := build_row ht hf ready
  have one (u) (e : FragScan.Pref q u) (hu : good i u)
      (r) (hr : r ∈ requests i) (need : needed i a r) : Gives i C u a b r := by
    rcases hb.1 with ⟨hm,hn⟩|⟨_,rfl⟩
    · exact f t u a b ht ⟨hu,hq.2.extend e⟩ hf hm hn r hr need
    · exact base hu r hr
  obtain ⟨u,eu,gu,all,le⟩ := aggregate hq.1 one
  have ea : m.stream.entry a := ⟨hf.1.1.clean,hf.1.1.ne⟩
  refine ⟨b,u,ea,eb,hb,⟨gu,hq.2.store ht.1 ea eb eu all⟩,
    reserve_cost hb (Nat.le_max_left _ _),m.R.trans le ?_⟩
  have hle : C * (requests i).length ≤ rowRate i C W + 3 :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _)
  exact m.R.mul_le_mul_left _ (FragModal.Replay.power_le_power (m := m.h.toGraphModel)
    (m.stream.cat a m.stream.sep) hle)

variable {D : Type} {R : Ops D} (H : R.Models i) (hi : 1 ≤ i)
local notation "μ" => words H hi

theorem spec_def (W : List Nat) (d : Nat) : (spec i W d).Defined (μ) :=
  ⟨fun hn hp ht ha hb => (row_def W d hn hp ht ha hb).yes,
   fun _ _ ht hq => (invariant_def H hi ht hq).yes⟩

theorem build_proof {p : H.ring.Word} {n : D} (f : Produce i C W d (μ) n p)
    (base : Defaults i C W (μ)) (src : good i (m := μ) p)
    (budget : R.le (cap (depth d) (rowRate i C W) (μ) p) n) :
    ∃ t : H.ring.Word, R.le t.scale n ∧ ∃ q : H.ring.Word, R.le q.scale n ∧
      Full W d (m := μ) n p t ∧ invariant i (m := μ) t q := by
  obtain ⟨t,ht,q,hq,c,k,g⟩ := FragTable.build (tallies.tree_defined (μ))
    (spec_def H hi W d) budget (empty _ i) (f.step base src)
  exact ⟨t,ht,q,hq,⟨c,k⟩,g⟩

def radius (A : Fm) := Marking.depth (extension lengthF) A

/-- No production assumption occurs here. Every entry has a raw formula
below its prefix and the exact final description is present. -/
theorem all_descriptions (W : List Nat) (A : Fm) {p : H.ring.Word}
    (h : (FragModal.Replay.stream H hi).accept (FragPositive.table H hi) p
      (H.ring.word (word A))) :
    let m := words H hi
    let k := degree (depth (radius A)) (cost W)
    let n := power m p.scale k
    ∃ t : m.R.Word, m.M.le t.code (power m (m.R.addFn p.code (m.R.emb 2)) (k+1)) ∧
      Full W (radius A) n p t ∧
      (∀ a b, m.stream.lookup t a b → Wrapped W b) ∧
      m.stream.lookup t (m.R.word (word A)) (m.R.word (word (desc W A))) := by
  obtain ⟨t,ht,hc,hk⟩ := literal_table W (radius A) H hi h
  exact ⟨t,ht,⟨hc,hk⟩,fun _ _ l => stored_wrap hc l,
    conclusion hc hk ((μ).stream.accept_member _ h)⟩

end
end SIT.FragNode.Pass
