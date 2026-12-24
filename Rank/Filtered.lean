import Rank.Retained

/-!
# The literal word after deletion by bit comprehension
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v u x y z : Text h} {i j k n a b l o d : m.X} {s t : m.Pos} {r : m.Page} {I : m.Source} {U : Theory} {L : Retained w I n}


namespace Retained
variable (L : Retained w I n)

def fetch (l : m.X) :=
  ∃ j, j < size w ∧ Keep w I n j ∧ ∃ k, k < 4 ∧
    4*L.f j+k=l ∧ Sharp.Bit m.R w.raw (4*j+k)

theorem fetch_scan : m.Scan (fetch L) := by
  unfold fetch
  apply (size_small w).ex_lt
  apply Scan.and ((keep_scan w I n).pre (Local.last m))
  apply (nat_small m 4).ex_lt
  apply Scan.and
  · exact L.use (Local.last m).lift
      (Q := fun a t => 4*t+a.2=a.1.1) (by scanning)
  scanning

theorem fetch_at (q : i < size w) (p : Keep w I n i) (b : j < 4) :
    L.fetch (4*L.f i+j) ↔ Sharp.Bit m.R w.raw (4*i+j) := by
  constructor
  · rintro ⟨k,_,d,l,t,e,f⟩
    have z : L.f k=L.f i := by
      rcases lt_trichotomy (L.f k) (L.f i) with g|g|g
      · exfalso; counting [nn j,nn l]
      · exact g
      exfalso; counting [nn j,nn l]
    obtain rfl := L.unique d p z
    have y := add_left_cancel e
    rw [← y]; exact f
  exact fun a => ⟨i,q,p,j,b,rfl,a⟩

end Retained

structure Copied (L : Retained w I n) (v : Text h) : Prop where
  len : size v = L.f (size w)
  copy : ∀ i, i < size w → Keep w I n i → ∀ d,
    m.lang.nibble w.code i d ↔ m.lang.nibble v.code (L.f i) d

theorem copy_exists (L : Retained w I n) : ∃ v, Copied L v := by
  let f := L.f (size w)
  have e : 4*f ≤ m.R.len w.code := by
    rw [word_len]
    counting [show f ≤ size w from L.bound _]
  obtain ⟨x,b,t⟩ := L.fetch_scan.comp h ((length_small w.code).mono e)
  obtain ⟨v,hv,r⟩ := Sharp.word_exists (m := W h) (n := f) (x := x) (z := w.code)
    (by rw [offset]; exact e) (by rw [offset]; exact b)
  have y : size v = L.f (size w) := hv
  refine ⟨v,y,?_⟩
  intro i q p d
  have a := L.strict p q le_rfl
  rw [digit_code q,digit_code (a.trans_eq y.symm),Sharp.digit_bits,Sharp.digit_bits,r]
  refine and_congr_right (fun _ => forall_congr' fun j => forall_congr' fun g => ?_)
  have l : j < (W h).R.emb 4 := g
  rw [emb,Nat.cast_ofNat] at l
  rw [add,add,offset,offset,t _ (show 4*L.f i+j < 4*f by unfold f; counting),L.fetch_at q p l]

theorem Copied.bar (c : Copied L v) (q : i < size w) (p : Keep w I n i) :
    Bar w i ↔ Bar v (L.f i) := by rw [Bar,Bar,token,token,c.copy _ q p]


end
end Rank.Print

