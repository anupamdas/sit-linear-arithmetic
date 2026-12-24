import SIT.FragCalcAtomPrint

/-!
# Discharging the marked atomic rows by ordinary proof blocks

Three slots suffice. A unary or binary rule can repeat a real name
in its unused slots. This adds no uncharged premise to the proof.
-/
namespace SIT.FragNode.Atomic
open Form Words Pass FragScan FragScan.Grammar FragTable FragPositive
open FragModal.Model (print)
open FragModal.Replay (Available Good Emits)
open FragCalc.Stable (Rate)
noncomputable section

variable {i C K E : Nat} {W : List Nat} {d : Tok} {r : Request}
  {D : Type} {R : FragBuss.Ops D} {H : R.Models i} {hi : 1 ≤ i}

local notation "M" => words H hi
local notation "B" => Names.bundle H hi
local notation "hp" => Names.hp hi

theorem arity (h : d ∈ tags) : (slots d).length = 1 ∨ (slots d).length = 2 ∨
    (slots d).length = 3 := by
  simp [tags] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem emit {v z : J → H.ring.Word} {q a : H.ring.Word}
    (hd : d ∈ tags) (typed : Names.Typed hi W K)
    (rate : Rate hp (Names.cost W) K E (assumptions W r) (output W d i r))
    (hq : Good (m := B) hp (table H hi) q)
    (g : ∀ j, Names.graph W (M) (v j) (z j))
    (le : ∀ j, R.le (v j).scale (FragModal.Replay.weight (B) a))
    (hn : ∀ j, Names.named (flag r) (M) (v j)) :
    Emits (m := B) hp (table H hi) E q a
      (line (m := B) hp (test i r) (combine (m := M) W d z)) := by
  have dat (j : J) := Names.input_data (H := H) (t := q) (q := q) typed
    (v := v j) (x := z j) (g j) (hn j) (le j) (Nat.le_refl _)
  let f (j : J) := Classical.choose (dat j)
  have spec (j) := Classical.choose_spec (dat j)
  have eq (j) : z j = FragName.Templates.wrap (m := B) hp W (f j) := (spec j).2.2.2.1
  have cap (j) : R.le (f j).scale (FragModal.power H.ring
      (FragModal.Replay.weight (B) a) (Names.cost W+1)) := by
    have l := FragModal.Replay.power_le_power (m := B)
      (((B).stream hp).cat a ((B).stream hp).sep) (Nat.le_succ (Names.cost W))
    exact H.ring.trans (spec j).2.2.1 l
  have u := rate (FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi))
    (f := f) hq (fun j => (spec j).1) (fun j => (spec j).2.1) cap
  rw [output,arg,line_print,body_word H hi (arity hd),← funext eq] at u
  apply u
  have prem (j) : Available (m := B) hp (table H hi) K q a
      (print (m := B) hp f (NodeCert.cert (Names.varType (flag r)) (arg (prev W j)))) := by
    rw [arg,line_print,prev,print_prefix H hi]
    have h := (spec j).2.2.2.2
    rw [eq j] at h
    exact h
  intro A h
  simp only [assumptions,prems,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> exact prem _

def Rates (hi : 1 ≤ i) (W : List Nat) (K E : Nat) (pairs : List (Tok × Request)) :=
  ∀ p ∈ pairs, Rate (Names.hp hi) (Names.cost W) K E (assumptions W p.2) (output W p.1 i p.2)

theorem rates (hi : 1 ≤ i) (pairs : List (Tok × Request)) (ok : ∀ p ∈ pairs, p.1 ∈ tags) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∀ K, ∃ E, Rates hi W K E pairs := by
  induction pairs with
  | nil => exact ⟨[],fun _ _ _ _ => ⟨0,by simp [Rates]⟩⟩
  | cons p ps ih =>
    obtain ⟨xs,g⟩ := stable hi (ok p (by simp)) p.2
    obtain ⟨ys,h⟩ := ih (fun p hp' => ok p (List.mem_cons_of_mem _ hp'))
    refine ⟨xs++ys,?_⟩
    intro W hw f K
    obtain ⟨l,a⟩ := ((g W hw (fun j hj => f j (List.mem_append_left _ hj))).fits
      (Names.hp hi)).emit (Names.cost W) K
    obtain ⟨n,b⟩ := h W hw (fun j hj => f j (List.mem_append_right _ hj)) K
    refine ⟨l+n,?_⟩
    intro p' h' m gram c q x u hq hf hc hl facts
    rcases List.mem_cons.mp h' with rfl|t
    · exact (a c hq hf hc hl facts).raise (Nat.le_add_right _ _)
    · exact (b p' t c hq hf hc hl facts).raise (Nat.le_add_left _ _)

def pairs (i : Nat) : List (Tok × Request) :=
  tags.flatMap (fun d => (requests i).map (fun r => (d,r)))

theorem library (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∃ K E, Names.Typed hi W K ∧ Rates hi W K E (pairs i) := by
  obtain ⟨xs,p⟩ := Names.table_blocks hi
  obtain ⟨ys,t⟩ := rates hi (pairs i) (by
    intro u hu
    obtain ⟨d,hd,a⟩ := List.mem_flatMap.mp hu
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp a
    exact hd)
  refine ⟨xs++ys,?_⟩
  intro W hw f
  obtain ⟨_,_,_,_,K,_,_,_,_,typed⟩ := p W hw (fun j hj => f j (List.mem_append_left _ hj))
  obtain ⟨E,r⟩ := t W hw (fun j hj => f j (List.mem_append_right _ hj)) K
  exact ⟨K,E,typed,r⟩

end
end SIT.FragNode.Atomic
