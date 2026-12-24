import Rank.QuietPages

/-!
# Placement of nonzero proof digits and type flags
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v u x y z : Text h} {i j k n a b l o d : m.X} {s t : m.Pos} {r : m.Page} {I : m.Source} {U : Theory}


theorem raw_bit (w : Text h) (d : Sharp.Bit m.R w.code i) :
    i=4*size w ∨ ∃ k, k < size w ∧ 4*k ≤ i ∧ i < 4*(k+1) ∧
      ¬m.lang.token w.code k .tick := by
  have v := bit_limit d
  rw [word_len] at v
  rcases (next_iff.mp v).eq_or_lt with s|s
  · exact .inl s
  obtain ⟨_,⟨k,rfl⟩,l,u⟩ := floor_exists ((length_small _).mono (bit_limit d).le)
    (show (0:m.X)<4 by norm_num)
  rw [mul_comm] at l u
  refine .inr ⟨k,by by_contra! q; counting,l,by counting,?_⟩
  intro t
  have p : m.lang.nibble w.code k 0 := (token ..).mp t
  obtain ⟨j,rfl⟩ := diff l
  have y : j < (4:m.X) := by counting
  have e := (Sharp.digit_bits.mp ((digit_iff h ..).mp p)).2 j
    (by rw [emb,Nat.cast_ofNat]; exact y)
  rw [add,offset] at e
  have g := bit_limit ((show _ ↔ Sharp.Bit m.R 0 j from e).mp d)
  rw [lzero] at g
  exact g (nn _)

theorem head_bit {k' : ℕ} {R : Rating h U} (P : Ideal R w)
    (g : Block w r) (e : Bool) (l : k' ≤ U.level) (b : Sharp.Bit m.R (P.tape e k') i) :
    i < size w ∧ ¬ m.lang.token w.code i .tick := by
  have y := (bit_limit b).trans_le (P.bound e k')
  obtain ⟨x,q,f,_⟩ := (P.spec e _ l i y).mp b
  have t : At w ⟨i,i+size x⟩ x := ⟨q,rfl⟩
  obtain ⟨d,c,h'⟩ := (g.head_tags _).mp (t.head_iff g f.1 0)
  refine ⟨y,?_⟩
  intro a
  have u := unique_token h h' a
  subst d
  exact (by decide : Tok.tick ∉ Sharp.Grammar.formTags) c

namespace Sheet

variable {J : Sheet m} {B : Fm}

theorem Issued.concentrated (p : J.Issued B w) (a : m.X) (f : ℕ → m.X) :
    Concentrated w (reload (J.region w) a f) := by
  intro i l g
  obtain ⟨k,d,t,u,_⟩ := p.site i l g
  exact ⟨k,d,t,u⟩

end Sheet


end
end Rank.Print

