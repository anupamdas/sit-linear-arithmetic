import Rank.ProdFacts

/-!
# Numerical certification of length and MSP
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X} {F G : m.X → Fact m} {r' t' g : m.X → m.X}


theorem Sentence.len (p : Light s g) (q : Light s r') :
    Sentence s (fun i d τ => τ (r' i) = d.O.len (τ (g i))) := by
  apply (p.bind 2 (q.bind 3 (Display.basic FragLengthGraph.length_wf))).congr
  intro i _ d τ σ
  apply (d.hl _).trans
  simp only [set_self,set_other (by decide : 2 ≠ 3),eq_comm]

theorem Can.len (h : Large s) (f : Fits s x) :
    Can s (fun d τ => τ (m.R.len x) = d.O.len (τ x)) := by
  apply Can.bits h f (Sentence.len (identity s) (identity s).len)
  · apply (Can.zero h).map
    intro d τ b
    rw [id,lzero,b]
    exact d.h.len_zero.symm
  intro i l nz
  have e := f.mono l
  have u := e.mono ((lle_self (m.R.half i)).trans (hle _))
  apply Can.both h ((Can.zero h).join h (Can.lt h e (lt_of_le_of_ne (nn _) nz.symm)))
    ((Can.half h e).join h (Can.succ h u))
  rintro d τ ⟨a,b⟩ ⟨c,e⟩ k
  rw [a] at b
  change τ (m.R.len (m.R.half i)) = d.O.len (τ (m.R.half i)) at k
  change τ (m.R.len i) = d.O.len (τ i)
  rw [show m.R.len i = m.R.len (m.R.half i)+1 from Blocks.Weak.half_len m.basic nz,e,k,c]
  exact (Blocks.Weak.half_len d.h b.ne').symm

theorem Sentence.msp (p : Light s g) (q : Light s r') (r : Light s t') :
    Sentence s (fun i d τ => τ (t' i) = d.O.msp (τ (g i)) (τ (r' i))) := by
  let e (i : ℕ) := if i=0 then 5 else if i=1 then 6 else 7
  have b : FragPresentation.Below 8 e := by
    refine ⟨by decide,?_⟩
    intro i
    unfold e
    split <;> first | decide | split <;> decide
  obtain ⟨a,_,wa,_,v⟩ := Blocks.Compiler.compile FragU.cleanLength (fun m => m.hl)
    (.eq (.var 2) (.msp (.var 0) (.var 1))) rfl b
  apply (p.bind 5 (q.bind 6 (r.bind 7 (Display.basic wa)))).congr
  intro i _ d τ σ
  apply (v d.toWorld _).trans
  rfl

theorem Can.msp (h : Large s) (f : Fits s x) (g : Fits s y) :
    Can s (fun d τ => τ (m.R.msp x y) = d.O.msp (τ x) (τ y)) := by
  rcases le_total (m.R.len x) y with e|e
  · refine Can.both h ((Can.len h f).join h (Can.le h g e)) (Can.zero h) ?_
    rintro d τ ⟨u,t⟩ z
    rw [u] at t
    rw [cut e,cut t,z]
  have u := Tiny.mono f e
  have a := Light.fixed f
  have q := a.msp (Part.id m).term
  apply Can.steps h u (Sentence.msp a (identity s) q)
  · refine (Can.zero h).map ?_
    intro d τ b
    rw [id,msp0,b]
    exact (d.h.msp_zero _).symm
  intro j l
  have v := g.mono l.le
  apply Can.both h (Can.succ h v) (Can.half h (q.fits j v))
  intro d τ b t l
  dsimp only [id] at *
  rw [b,msps,t,l]
  exact (d.h.msp_succ ..).symm


end
end Rank.Gap

