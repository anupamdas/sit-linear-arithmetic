import Rank.Shortest

/-!
# Total decoding of word codes in the ambient model
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] 


abbrev W0 (m : Engine) [Engine.Wide m] := W (level m)
abbrev T (m : Engine) [Engine.Wide m] := Text (level m)
abbrev nil (m : Engine) [Engine.Wide m] : T m := empty (level m)
abbrev tok (m : Engine) [Engine.Wide m] (d : Tok) : T m := tag (level m) d
abbrev std (m : Engine) [Engine.Wide m] (a : Fm) : T m := wordOf (level m) a
abbrev letter (m : Engine) [Engine.Wide m] (i : ℕ) : T m := (W0 m).R.word (varWord i)
abbrev S0 (m : Engine) [Engine.Wide m] := (W0 m).stream
abbrev lab (m : Engine) [Engine.Wide m] := (halfRating (level m)).labels
abbrev legal (w : T m) := (S0 m).clean w
abbrev holds (w : T m) := (S0 m).good ((S0 m).ok (lab m)) w
abbrev has (w x : T m) := (S0 m).member w x
abbrev proves (w x : T m) := (S0 m).accept (lab m) w x

def coded (p : m.X) := ∃ w : T m, w.code = p

open Classical in
def text (p : m.X) : T m := if h : coded p then h.choose else nil m

theorem read_text {p : m.X} (h : coded p) : (text p).code = p := by
  rw [text,dif_pos h]; exact h.choose_spec

theorem as_text (x : T m) : text x.code = x :=
  FragWord.Word.code_inj (W0 m).ind (read_text ⟨x,rfl⟩)

theorem eqcode {x y : T m} : x=y ↔ x.code=y.code :=
  ⟨fun e => congrArg _ e,FragWord.Word.code_inj (W0 m).ind⟩

theorem text_coded (p : m.X) :
    coded p ↔ ∃ n, n ≤ m.R.len p ∧ m.R.len p = 4*n+1 := by
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨_,width_le x,word_len x⟩
  rintro ⟨n,_,e⟩
  obtain ⟨x,u,_⟩ := from_code (level m) e
  exact ⟨x,u⟩

theorem code_eq (w : T m) :
    (w.code : m.X) = twoPow (4*size w)+w.raw := by
  obtain ⟨v,e,g⟩ := word_edge w
  rw [word_code,g,show twoPow (4*size w)=v+1 by
    rw [twoPow,(last2_spec _ _).mpr e]]

theorem code_below (w : T m) : (w.code : m.X) < twoPow (4*size w+1) :=
  (le_twoPow ..).mp (word_len w).le

theorem size_code (w : T m) : size w ≤ (w.code : m.X) := (width_le _).trans (lle_self _)

theorem code_nil (m : Engine) [Engine.Wide m] : ((nil m).code : m.X) = 1 := by
  change ((W0 m).R.word []).code = _
  rw [(W0 m).R.word_code,emb]
  exact Nat.cast_one


end
end Rank.Warp

