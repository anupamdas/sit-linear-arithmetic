import Pair.Unary
import Pair.Rows

/-!
# Identifying the arity census in any model of sharp successor induction

The compressed count reader supplies a reference value only in the proof.
The graph tested on words will be the two finite halving tapes.
-/
namespace Rank.PairScan
open SIT SIT.Words SIT.Sharp Engine
noncomputable section

variable {m : Engine} {P : m.X → Prop} {n : m.X}

theorem ledger_law (L : Ledger m n P) :
    PrefixLaw m.R n P (fun i v => L.f i = v) := by
  refine ⟨fun _ _ => ⟨_,rfl⟩,fun _ a b => a.symm.trans b,?_,L.init,?_⟩
  · rintro i _ l rfl
    obtain ⟨v,d,b⟩ := L.diff (nn i) l
    unfold Ledger.Delta at d
    rw [L.init] at d
    rw [← d]
    exact b
  · rintro i _ _ l rfl rfl
    exact L.step i l

def Query (ts : List Tok) (s : World) (w : s.R.Word) (z : s.D) :=
  Value (m := ofSharp s) (s.h.size w) (Letters ts s w.raw) z

variable (ts : List Tok) (s : World) (w : s.R.Word)

theorem letters_scan :
    (ofSharp s).Scan (fun i : (ofSharp s).X => Letters ts s w.raw i) := by
  refine ⟨[w.raw],?_⟩
  exact fun _ _ c i => (letters_test ts).sharp (c w.raw (by simp)) i

theorem size_small : Small (m := ofSharp s) (s.h.size w) :=
  ⟨w.code, size_bound w⟩

theorem tally_ref (L : Ledger (ofSharp s) (s.h.size w) (Letters ts s w.raw)) :
    L.f (s.h.size w) = Grammar.tallies.tally ts s w := by
  have t : Census.Hosted s.O (fun i b => L.f i = b) := Print.hosted (m := ofSharp s) (F := fun i b => L.f i = b) L.scan
  exact (letters_test ts).eq_at (m := s) (size_bound w)
    (s.h.discrete.refl _) t (ledger_law L) rfl (fun _ _ => Iff.rfl)

end
end Rank.PairScan
