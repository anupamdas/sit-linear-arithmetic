import SIT.FragAxiomKnown
import SIT.FragNodeRead
import SIT.FragNodeEquationProof

/-!
# Recovering constructor equations for an arithmetic axiom frame

Recover each local equation at a marked node. Repeated occurrences are
identified by the same table key or by uniqueness of the name graph.
-/
namespace SIT.FragAxiom
open FragBuss FragNode FragNode.Pass FragPositive FragScan Words
open FragScan.Grammar (tallies slots)
open FragNode.Layout (Kind node_unary node_binary node_ternary)
open FragName.Templates (headers)
noncomputable section
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {hi : 1 ≤ i}
  {W : List Nat} {k : Nat} {n : D} {p t : H.ring.Word}
local notation "M" => words H hi
variable {h : Full W k (m := words H hi) n p t} {ρ f : Env (concrete H hi)} {d : Tok} {a b c : Term}

private theorem sound (W : List Nat) (m : FragTable.Model) :
    Layout.NameSound m (Names.graph W m) := fun g => (Names.graph_out g).1

theorem Known.kind (ha : Known h ρ f a) : Kind (M) a.flag (a.eval ρ) := by
  unfold Kind
  split
  · exact ha.2.1 ‹_›
  · exact ha.2.2.1 ‹_›

theorem Known.output {u : H.ring.Word} (ha : Known h ρ f a)
    (hu : Layout.input (m := M) (Names.graph W (M)) t a.flag (a.eval ρ) u) :
    u = (M).R.word (headers W) ⋄ f a := by
  have hit := ha.1
  unfold Layout.input at hu
  unfold Term.hit at hit
  split at hu
  · next e =>
    rw [if_pos e] at hit
    obtain ⟨r,hr⟩ := hu.2
    obtain ⟨s,hs⟩ := hit
    exact (h.1.2.1 _ _ _ _ _ hr hs).2
  · next e =>
    rw [if_neg e] at hit
    exact Names.graph_unique hu hit

theorem get1 (hv : (Term.one d a).valid) (root : Known h ρ f (.one d a))
    (ha : Known h ρ f a) :
    (M).R.word (headers W) ⋄ f (.one d a) = (M).R.word ((layout W).header d) ⋄
      (M).R.word ((layout W).pre d 0) ⋄ ((M).R.word (headers W) ⋄ f a) := by
  have e : slots d = [a.flag] := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hv).1).2
  have node := root.2.2.2 (Nat.succ_pos _)
  rw [Term.eval] at node
  obtain ⟨_,hu,he⟩ := node_unary node e
  rw [he,ha.output hu]

theorem get2 (hv : (Term.two d a b).valid) (root : Known h ρ f (.two d a b))
    (ha : Known h ρ f a) (hb : Known h ρ f b) :
    (M).R.word (headers W) ⋄ f (.two d a b) = (M).R.word ((layout W).header d) ⋄
      (M).R.word ((layout W).pre d 1) ⋄ ((M).R.word (headers W) ⋄ f a) ⋄
      (M).R.word ((layout W).pre d 0) ⋄ ((M).R.word (headers W) ⋄ f b) := by
  simp only [Term.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  have node := root.2.2.2 (Nat.succ_pos _)
  rw [Term.eval] at node
  obtain ⟨_,_,hu,hv',he⟩ := node_binary (sound W (M)) node hv.1.1.2 ha.kind
  rw [he,ha.output hu,hb.output hv']

theorem get3 (hv : (Term.three d a b c).valid) (root : Known h ρ f (.three d a b c))
    (ha : Known h ρ f a) (hb : Known h ρ f b) (hc : Known h ρ f c) :
    (M).R.word (headers W) ⋄ f (.three d a b c) = (M).R.word ((layout W).header d) ⋄
      (M).R.word ((layout W).pre d 2) ⋄ ((M).R.word (headers W) ⋄ f a) ⋄
      (M).R.word ((layout W).pre d 1) ⋄ ((M).R.word (headers W) ⋄ f b) ⋄
      (M).R.word ((layout W).pre d 0) ⋄ ((M).R.word (headers W) ⋄ f c) := by
  simp only [Term.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  have node := root.2.2.2 (Nat.succ_pos _)
  rw [Term.eval,FragWord.Word.cat_assoc (M).ind.laws (a.eval ρ)] at node
  obtain ⟨_,_,_,hu,hv',hw,he⟩ := node_ternary (sound W (M)) node hv.1.1.1.2 ha.kind hb.kind
  rw [he,ha.output hu,hb.output hv',hc.output hw]

end
end SIT.FragAxiom
