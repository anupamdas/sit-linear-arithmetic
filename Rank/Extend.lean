import Rank.Given

/-!
# One new justified line and the actual bounded arithmetic formula
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

variable {A B : Fm}

def Incoming (I : m.Source) (n : m.X) (B : Fm) : Prop :=
  (∃ A, Available I n (code (Form.imp A B)) ∧ Available I n (code A)) ∨
    ∃ A j, B=Form.all j A ∧ Available I n (code A)

theorem Incoming.map (v : Incoming I n B) (f : Ink I J 0 n U) : Incoming J n B := by
  have e : 0+n ≤ n := by rw [zero_add]
  rcases v with ⟨A,t,d⟩|⟨A,j,y,t⟩
  · exact .inl ⟨A,f.available t e,f.available d e⟩
  exact .inr ⟨A,j,y,f.available t e⟩

theorem Incoming.step (v : Incoming I s.start B) (e : r.toInput = I)
    (b : s.stop ≤ m.R.len I.p) (p : s.spells I.p (code B))
    (y : r.parsed U s) (z : r.blank U s.stop) : r.checked U s := by
  rw [Print.checked]
  refine ⟨y,z,.inr ?_⟩
  rcases v with ⟨A,t,d⟩|⟨A,j,rfl,t⟩
  · exact .inr (use_mp e b A B (OnPaper.of_spells b p) t d)
  · exact .inl (use_gen e b A j (OnPaper.of_spells b p) t)

theorem Waiting.close (g : Waiting r U i) (x : r.a=code B)
    (f : Ink r.toInput J n r.m U) (v : Incoming J n B) : J.ending U (n+i) := by
  obtain ⟨p,c⟩ := f.move_end g.bundle g.hi g.endAt
  have hi : i < r.top := (lt_add_one i).trans_eq g.top.symm
  let s : m.Pos := ⟨0,i⟩
  have w := f.says (s := s) (x := r.a) g.hi ⟨g.line,(g.mask i g.hi).mpr rfl,g.spells⟩
  have hs : (atOffset n s).start=n := add_zero n
  have y : (atOffset n s).stop ≤ m.R.len J.p :=
    (add_le_add_left g.hi.le _).trans f.copy.hi
  have z := w.spells
  rw [x] at z
  have h : Incoming J (atOffset n s).start B := by rw [hs]; exact v
  refine c.send (unit_lines (s := atOffset n s) c.setup (congrArg (n+·) g.start) c.eq
    (f.numbered (s := s) rfl (g.top.le.trans g.size.ge) p hi g.numbered)
    (h.step rfl y z ((p.parsed (s := s) hi.le).mpr g.parsed)
      ((p.blank hi).mpr g.blank)))

theorem Packet.extend (p : Packet I .pind n) (u : Incoming I n B) :
    ∃ x, m.R.sat (Blocks.pair x (code B)) (functional .pind) := by
  obtain ⟨r,i,g,y⟩ := waiting m B
  obtain ⟨L,b,z,x,f,k⟩ := added p g.bundle
  have q : Packet L .pind (n+r.m) := by
    refine ⟨b,by rw [x]; exact k.finishes g.last,combined p f k ?_⟩
    intro j l h
    rw [(g.mask _ l).mp h]
    exact g.close y k (u.map f)
  exact ⟨L.p,by rw [← y,← x]; exact q.witness z⟩


end
end Rank.Engine

