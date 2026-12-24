import Rank.IncludeFlat
import Rank.Split

/-! The converse fails even at the fixed conclusion of falsity. -/

namespace Rank.Whole

open SIT SIT.Semantics SIT.Form Blocks.Parser
open Blocks (S Proves)

theorem segmented_not_flat :
    ¬Proves S (imp (box .pind bot) (Flat.box .pind bot)) := by
  obtain ⟨_,⟨x⟩,M,d,f,g⟩ := Face.distinguish
  let σ := fun _ : ℕ => x
  exact fun h => f σ (Blocks.sound d h σ (g σ))

theorem segmented_not_flat_check :
    ¬Proves S (all 3 (all 2 (imp (printed .pind).check (Flat.printed .pind).check))) := by
  obtain ⟨D,⟨x⟩,M,d,f,g⟩ := Face.distinguish
  let σ := fun _ : ℕ => x
  intro h
  haveI : Nonempty D := ⟨x⟩
  have t := Blocks.sound d h σ
  obtain ⟨R,rfl,b,l,j⟩ := Blocks.expansion.mp d
  let m : Blocks.World := ⟨D,R,b,l⟩
  let a := m.std.emb (Words.code bot)
  obtain ⟨p,v⟩ := ((reads .pind).box m bot σ).mp (g σ)
  have e := t p a
  change m.M.sat (Semantics.set (Semantics.set σ 3 p) 2 a)
    (imp (printed .pind).check (Flat.printed .pind).check) at e
  rw [Str.sat,reads .pind m,Flat.reads .pind m,set_other (by decide : 3 ≠ 2),
    set_self,set_self] at e
  exact f σ (((Flat.reads .pind).box m bot σ).mpr ⟨p,e v⟩)

end Rank.Whole
