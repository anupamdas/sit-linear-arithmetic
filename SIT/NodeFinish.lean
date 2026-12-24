import SIT.NodeJoint

/-!
# The exact remaining local premises for the ordinary checker

Closing the two finite template families is sufficient. All choices of
prefix, all bounded constructions on the nonstandard input, the last
literal line, and the transfer by completeness are handled here.
-/
namespace SIT.NodeLayout
open Semantics Scan Words OrdinaryH UniformB
open Arithmetic (base)

def Ready (P : List Nat → Prop) :=
  ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) → P W

variable {P Q : List Nat → Prop} {k : Nat}

theorem Ready.and (h : Ready P) (g : Ready Q) : Ready (fun W => P W ∧ Q W) := by
  obtain ⟨xs,hx⟩ := h
  obtain ⟨ys,hy⟩ := g
  exact ⟨xs ++ ys,fun W hW h =>
    ⟨hx W hW (fun i hi => h i (List.mem_append_left _ hi)),
     hy W hW (fun i hi => h i (List.mem_append_right _ hi))⟩⟩

theorem Ready.pick (h : Ready P) : ∃ W, 0 ∉ W ∧ P W := by
  obtain ⟨xs,hx⟩ := h
  let W := xs.filter (· != 0)
  have hw : 0 ∉ W := by simp [W]
  exact ⟨W,hw,hx W hw (by intro i hi hn; simp [W,hi,hn])⟩

def CertificateFamily (k : Nat) := Ready (fun W => ∃ C, Certificates W k C)
def AxiomFamily (k : Nat) := Ready (fun W => ∃ E, AxiomCase W k E)

theorem families (hc : CertificateFamily k) (ha : AxiomFamily k) :
    ∃ W, 0 ∉ W ∧ (∃ C, Certificates W k C) ∧ (∃ E, AxiomCase W k E) ∧
      (∃ G, AuxGen.Case W G) ∧ (∃ R, CacheCase W R) := by
  have gen : Ready (fun W => ∃ G, AuxGen.Case W G) := AuxGen.complete
  have imp : Ready (fun W => ∃ R, CacheCase W R) := by
    obtain ⟨xs,h⟩ := cache_rate
    exact ⟨xs,fun W hW s => h W s hW⟩
  exact (Ready.and hc (Ready.and ha (gen.and imp))).pick

theorem ordinary_bound (A : Fm) (hk : A.len ≤ k)
    (hc : CertificateFamily k) (ha : AxiomFamily k) :
    ∃ j, Provable base (replaySentence checker A j) := by
  obtain ⟨W,hW,⟨C,hc⟩,⟨E,ha⟩,⟨G,hg⟩,⟨R,hr⟩⟩ := families hc ha
  exact SIT.WordReplay.sentence reads anchors (joint hk hc ha hg hr)
    (reads.last_imp (describes hW A))

theorem ordinary_d3 (A : Fm) (hk : A.len ≤ k)
    (hc : CertificateFamily k) (ha : AxiomFamily k) :
    Provable base (Form.imp (theory.box A) (theory.box (theory.box A))) := by
  obtain ⟨j,hj⟩ := ordinary_bound A hk hc ha
  exact (d3_iff A).mpr ((bounded_iff A j).mp hj).replay

theorem ordinary_sit (hk : theory.G.len ≤ k)
    (hc : CertificateFamily k) (ha : AxiomFamily k) :
    Provable base (Form.imp theory.Con (Form.neg (theory.box theory.Con))) := by
  obtain ⟨W,hW,⟨C,hc⟩,⟨E,ha⟩,⟨G,hg⟩,⟨R,hr⟩⟩ := families hc ha
  exact SIT.WordReplay.sit reads anchors (joint hk hc ha hg hr)
    (reads.last_imp (describes hW theory.G))

end SIT.NodeLayout
