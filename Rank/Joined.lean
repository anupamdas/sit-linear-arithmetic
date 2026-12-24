import Rank.Says

/-!
# Two supplied proofs can be joined in the lower theory
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

variable {L : m.Source}

theorem interval (l : i < n+k) : i < n ∨ ∃ j, j < k ∧ i=n+j := by
  rcases lt_or_ge i n with f|f
  · exact .inl f
  obtain ⟨j,rfl⟩ := diff f
  exact .inr ⟨_,(add_lt_add_iff_left _).mp l,rfl⟩

theorem added (p : Packet I U n) (z : Bundle J U k) :
    ∃ L, Bundle L U (n+k) ∧ Normal L U ∧ L.a=J.a ∧ Ink I L 0 n U ∧ Ink J L n k U := by
  obtain ⟨q,len,b,c⟩ := splice_word p.toBundle z
  obtain ⟨L,rfl,t,l,s,d,e⟩ := splice_bands p.toBundle z q
  have g : Ink I L 0 n U :=
    d.ink b (by rw [len]; counting [nn k]) (.inl rfl) (.inl rfl)
  have y := g.finishes p.last
  rw [zero_add] at y
  obtain ⟨f,u⟩ := borders y
  refine ⟨L,⟨len,p.big.trans le_self_add,l,?_⟩,s,t,g,e.ink c len.ge f u⟩
  intro i a
  rcases interval a with h|⟨j,h,rfl⟩
  · obtain ⟨x,l,v⟩ := p.good i h
    exact ⟨x,l,by simpa only [zero_add] using (b.digits i h x).mp v⟩
  obtain ⟨x,l,v⟩ := z.good j h
  exact ⟨x,l,(c.digits j h x).mp v⟩

theorem combined (p : Packet I U n) (f : Ink I L 0 n U)
    (g : Ink J L n k U) (last : ∀ j, j < k → J.marks j → L.ending U (n+j)) :
    SignedOff L U (n+k) := by
  intro i l e
  rcases interval l with t|⟨j,t,rfl⟩
  · rw [← zero_add i] at e ⊢
    exact f.ending p.toBundle t (p.checked i t ((f.mask _ t).mp e))
  exact last j t ((g.mask j t).mp e)

theorem Packet.join (p : Packet I U n) (q : Packet J U k) :
    ∃ L, Packet L U (n+k) ∧ Ink I L 0 n U ∧ Ink J L n k U := by
  obtain ⟨L,b,_,e,f,g⟩ := added p q.toBundle
  exact ⟨L,⟨b,e.symm ▸ g.finishes q.last,combined p f g
    (fun i t h => g.ending q.toBundle t (q.checked i t h))⟩,f,g⟩

theorem Packet.both (p : Packet I U n) (q : Packet J U k) :
    ∃ L, Packet L U (n+k) ∧ Available L (n+k) I.a ∧ Available L (n+k) J.a := by
  obtain ⟨L,z,f,g⟩ := p.join q
  exact ⟨L,z,f.available p.last.offered (by rw [zero_add]; exact le_self_add),
    g.available q.last.offered le_rfl⟩


end
end Rank.Engine

