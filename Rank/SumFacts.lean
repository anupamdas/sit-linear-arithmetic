import Rank.Successor

/-!
# Addition with both carry cases certified inside the original calculus
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X} {F G : m.X → Fact m} {r' t' g : m.X → m.X}


theorem Can.down (h : Large s) (u : Tiny s n) (q : Sentence s F)
    (a : Can s (F n)) (b : ∀ j, j < n → Can s (fun d τ => F (j+1) d τ → F j d τ)) :
    Can s (F 0) := by
  have g : Sentence s (fun i => F (cutSub n i)) := by
    obtain ⟨w,e,d⟩ := q
    exact ⟨fun i => w (cutSub n i),compose e.code ((Dfn.const n).cutSub (Part.id m).term),
      fun i _ => d _ (u.fits.mono (cutSub_le n i))⟩
  have t : cutSub n n = 0 := by have := cutSub_of_le (le_refl n); counting
  rw [← t]
  apply Can.steps h u g
  · have z := cutSub_of_le (nn n)
    rw [zero_add] at z
    simpa only [z] using a
  intro j l
  have x := cutSub_of_le l.le
  have y := cutSub_of_le (step l)
  have r := b (cutSub n (j+1)) (by counting [nn j])
  rwa [show cutSub n (j+1)+1 = cutSub n j from by counting] at r

theorem Can.sum_step (h : Large s) (f : Fits s x) (g : Fits s y)
    (a : u = 2*x ∨ u = 2*x+1) (b : v = 2*y ∨ v = 2*y+1) :
    Can s (fun _ τ => τ (x+y) = τ x + τ y → τ (u+v) = τ u+τ v) := by
  have k := f.add g h
  rcases a with rfl | rfl <;> rcases b with rfl | rfl
  · refine Can.both h ((Can.even h f).join h (Can.even h g)) (Can.even h k) ?_
    rintro d τ ⟨e,l⟩ t p
    rw [← mul_add,t,p,e,l,mul_add]
  · refine Can.both h ((Can.even h f).join h (Can.odd h g)) (Can.odd h k) ?_
    rintro d τ ⟨e,l⟩ t p
    rw [← add_assoc,← mul_add,t,p,e,l,mul_add,add_assoc]
  · refine Can.both h ((Can.odd h f).join h (Can.even h g)) (Can.odd h k) ?_
    rintro d τ ⟨e,l⟩ t p
    rw [add_right_comm,← mul_add,t,p,e,l]
    ring
  refine Can.both h ((Can.odd h f).join h (Can.odd h g))
    ((Can.even h (k.next h)).join h (Can.succ h k)) ?_
  rintro d τ ⟨e,l⟩ ⟨t,r⟩ p
  rw [show 2*x+1+(2*y+1)=2*(x+y+1) by ring,t,r,p,e,l]
  ring

theorem Can.add (h : Large s) (f : Fits s x) (g : Fits s y) :
    Can s (fun _ τ => τ (x+y) = τ x+τ y) := by
  have a := (Light.fixed f).msp (Part.id m).term
  have b := (Light.fixed g).msp (Part.id m).term
  let J := m.R.len x + m.R.len y
  have t := Tiny.add f g
  have ini : Can s (fun _ τ =>
      τ (m.R.msp x J+m.R.msp y J) = τ (m.R.msp x J)+τ (m.R.msp y J)) := by
    rw [cut (le_self_add : m.R.len x ≤ J),cut (le_add_self : m.R.len y ≤ J),add_zero]
    exact (Can.zero h).map fun d τ e => by simp [e]
  have r := down h t (Sentence.add a b (a.add b h)) ini (fun j hj =>
    sum_step h (a.fits (j+1) (t.fits.mono (step hj))) (b.fits (j+1)
      (t.fits.mono (step hj))) (shift_eq x j) (shift_eq y j))
  simpa only [msp0] using r


end
end Rank.Gap

