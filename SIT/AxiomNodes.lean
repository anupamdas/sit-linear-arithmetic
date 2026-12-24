import SIT.AxiomFrame
import SIT.NodeEquationProof

/-!
# Recovering constructor equations for an arithmetic axiom frame

Recover each local equation at a marked node. Repeated occurrences are
identified by the same table key or by uniqueness of the name graph.
-/
namespace SIT.AxiomFrame
open Scan Words
open Scan.Grammar (counts slots)
open Param (Model)
open NodeLayout (Data layout)
open BodyPass.Layout (Kind node_unary node_binary node_ternary)
open NameDescriptions (headers)
variable {W : List Nat} {k : Nat} {A : Fm} {m : Model} {p t : m.R.Word} {ρ f : Env m}

def Known (h : Data W k A p t) (ρ f : Env m) (i : Term) :=
  i.hit h ρ f ∧ (i.flag → counts.form m (i.eval ρ)) ∧ (¬i.flag → (i.eval ρ).isName) ∧
    (0 < i.level → (layout W).node counts m h.cap t (i.eval ρ) (m.R.word (headers W) ⋄ f i))

variable {h : Data W k A p t} {d : Tok} {a b c : Term}

theorem Known.kind (ha : Known h ρ f a) : Kind counts m a.flag (a.eval ρ) := by
  unfold Kind
  split
  · exact ha.2.1 ‹_›
  · exact ha.2.2.1 ‹_›

theorem Known.output {u : m.R.Word} (ha : Known h ρ f a)
    (hu : (layout W).input counts m h.cap t a.flag (a.eval ρ) u) :
    u = m.R.word (headers W) ⋄ f a := by
  have hit := ha.1
  unfold BodyPass.Layout.input at hu
  unfold Term.hit at hit
  split at hu
  · next e =>
    rw [if_pos e] at hit
    obtain ⟨r,hr⟩ := hu.2
    obtain ⟨s,hs⟩ := hit
    exact (h.checked.2.1 _ _ _ _ _ hr hs).2
  · next e =>
    rw [if_neg e] at hit
    exact NameDescriptions.Describes.unique hu hit

theorem get1 (hv : (Term.one d a).valid) (hi : Known h ρ f (.one d a))
    (ha : Known h ρ f a) :
    m.R.word (headers W) ⋄ f (.one d a) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f a) := by
  have e : slots d = [a.flag] := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hv).1).2
  have node := hi.2.2.2 (Nat.succ_pos _)
  rw [Term.eval] at node
  obtain ⟨_,hu,he⟩ := node_unary node e
  rw [he,ha.output hu]

theorem get2 (hv : (Term.two d a b).valid) (hi : Known h ρ f (.two d a b))
    (ha : Known h ρ f a) (hb : Known h ρ f b) :
    m.R.word (headers W) ⋄ f (.two d a b) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 1) ⋄ (m.R.word (headers W) ⋄ f a) ⋄
      m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f b) := by
  simp only [Term.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  have node := hi.2.2.2 (Nat.succ_pos _)
  rw [Term.eval] at node
  obtain ⟨_,_,hu,hv',he⟩ := node_binary node hv.1.1.2 ha.kind
  rw [he,ha.output hu,hb.output hv']

theorem get3 (hv : (Term.three d a b c).valid) (hi : Known h ρ f (.three d a b c))
    (ha : Known h ρ f a) (hb : Known h ρ f b) (hc : Known h ρ f c) :
    m.R.word (headers W) ⋄ f (.three d a b c) = m.R.word ((layout W).header d) ⋄
      m.R.word ((layout W).pre d 2) ⋄ (m.R.word (headers W) ⋄ f a) ⋄
      m.R.word ((layout W).pre d 1) ⋄ (m.R.word (headers W) ⋄ f b) ⋄
      m.R.word ((layout W).pre d 0) ⋄ (m.R.word (headers W) ⋄ f c) := by
  simp only [Term.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  have node := hi.2.2.2 (Nat.succ_pos _)
  rw [Term.eval,assoc (a.eval ρ)] at node
  obtain ⟨_,_,_,hu,hv',hw,he⟩ := node_ternary node hv.1.1.1.2 ha.kind hb.kind
  rw [he,ha.output hu,hb.output hv',hc.output hw]

end SIT.AxiomFrame
