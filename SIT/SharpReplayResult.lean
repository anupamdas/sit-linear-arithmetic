import SIT.SharpReplayAssembly
import SIT.SharpReplayUnion
import SIT.SharpDescriptions

/-!
# Chronological replay with a supplied initial certificate proof

The only proof production still required by this interface is the
certificate prefix and the local axiom blocks. The description data,
three binary scripts, sharp readers for chronological blocks, compaction,
induction on the printed lines, and final implication are handled here
and in the imported modules.
-/
namespace SIT.Sharp.Padded
open FragDef Semantics Words
variable {A : Fm} {W : List Nat} {d C k : Nat}

def Supply (A : Fm) (W : List Nat) (d C k : Nat) : Prop :=
  ∀ {m : World} {p : m.R.Word},
    m.stream.accept (Chronological.L m) p (m.R.word (word A)) →
    ∀ u : Build.Data p d W,
      ∃ (Γ : Ctx m.D) (σ : Val m.D) (x : Γ.X) (b : m.R.Word) (R : Rows m),
        Γ.sat σ x ∧ ValidPrefix b ∧
        m.O.le (m.h.size b) (m.O.mul (m.R.emb C) (m.O.len p.code)) ∧
        Certificates b u ∧ RowReader m Γ p R ∧ AxKit b u k R

theorem scripts (g : Binary.Programs W) (depth : A.len ≤ d) (s : Supply A W d C k) :
    Chronological.Scripts A W (C + (lineRate g k + lineRate g k)) := by
  intro m p input
  obtain ⟨u⟩ := Build.for_accepted input d W
  obtain ⟨Γ,σ,x,b,R,hx,good,budget,cert,rd,ax⟩ := s input u
  let j := lineRate g k
  have layout := tape_layout (first_fits u g input.1 ax.fits) (major_fits u g input.1 k)
    (first_unique u g ax.unique) (major_unique u g input.1)
  apply u.withReaders hx
  intro Δ r e τ y hy _ h
  have read : Reader m Δ (tape p j (first u g R) (major u g)) :=
    tape_reader j h.input (first_reader u g h (RowReader.lift rd e)) (major_reader u g h)
  exact Partition.run u (assemble u g input.1 cert ax j) layout hy read good budget depth
    (m.stream.accept_member _ input)

theorem linear (g : Binary.Programs W) (hw : 0 ∉ W) (depth : A.len ≤ d)
    (s : Supply A W d C k) : ∃ n, Ordinary.Linear A n :=
  Chronological.linear_of_scripts hw (scripts g depth s)

theorem polynomial (g : Binary.Programs W) (hw : 0 ∉ W) (depth : A.len ≤ d)
    (s : Supply A W d C k) : ∃ n, T0.Proves (UniformB.replaySentence Ordinary.checker A n) := by
  obtain ⟨n,h⟩ := linear g hw depth s
  exact ⟨_,Ordinary.polynomial_of_linear h⟩

theorem sit (g : Binary.Programs W) (hw : 0 ∉ W) (depth : Ordinary.fixed.len ≤ d)
    (s : Supply Ordinary.fixed W d C k) : T0.Proves Ordinary.goal :=
  Chronological.sit_of_scripts hw (scripts g depth s)

end SIT.Sharp.Padded
