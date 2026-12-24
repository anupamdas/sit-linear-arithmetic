import Rank.Display

/-!
# Successor and binary iteration of short numerical assertions
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X} {F G : m.X → Fact m} {r' t' g : m.X → m.X}


open Sharp.Recast

theorem Shows.form {G : Open m} (h : Large s) (e : Shows s G w) : Formed w := by
  obtain ⟨A,_,rfl,_⟩ := e
  exact write_form (label_letters h).valid A

theorem Can.steps (h : Large s) (u : Tiny s n) (d : Sentence s F)
    (a : Can s (F 0)) (b : ∀ j, j < n → Can s (fun m τ => F j m τ → F (j+1) m τ)) :
    Can s (F n) := by
  obtain ⟨w,t,g⟩ := d
  have v (i : m.X) (e : i ≤ n) := g i (u.fits.mono e)
  refine ((v n le_rfl).short h).mpr (Brief.series h u t (fun i y => (v i y).form h)
    (((v 0 (nn _)).short h).mp a) ?_)
  intro i l
  exact (Shows.short (G := fun m τ => F i m τ → F (i+1) m τ) h
    ((v i l.le).imp (v _ (step l)))).mp (b i l)

theorem Can.bits (h : Large s) (u : Fits s n) (d : Sentence s F)
    (a : Can s (F 0)) (b : ∀ j, j ≤ n → j ≠ 0 →
      Can s (fun d τ => F (m.R.half j) d τ → F j d τ)) :
    Can s (F n) := by
  obtain ⟨w,t,g⟩ := d
  have v (i : m.X) (e : i ≤ n) := g i (u.mono e)
  refine ((v n le_rfl).short h).mpr (Brief.binary h u t (fun i y => (v i y).form h)
    (((v 0 (nn _)).short h).mp a) ?_)
  intro i l z
  exact (Shows.short (G := fun d τ => F (m.R.half i) d τ → F i d τ) h
    ((v _ ((hle _).trans l)).imp (v i l))).mp (b i l z)

structure Light (s : m.X) (r : m.X → m.X) : Prop where
  graph : m.Dfn r
  fits : ∀ i, Fits s i → Fits s (r i)

omit [Engine.Wide m] in
theorem identity (s : m.X) : Light s id :=
  ⟨(Part.id m).term,fun _ e => e⟩
omit [Engine.Wide m] in
theorem Light.fixed (u : Fits s x) : Light s (fun _ => x) :=
  ⟨Dfn.const _,fun _ _ => u⟩

theorem Light.msp (a : Light s g) (f : m.Dfn r') :
    Light s (fun i => m.R.msp (g i) (r' i)) :=
  ⟨a.graph.msp f,fun i h => (a.fits i h).mono (Blocks.Weak.msp_le m.basic _ _)⟩
theorem Light.len (a : Light s g) : Light s (fun i => m.R.len (g i)) :=
  ⟨a.graph.len,fun i t => (a.fits i t).mono (lle_self _)⟩
theorem Light.half (a : Light s g) : Light s (fun i => m.R.half (g i)) :=
  ⟨a.graph.half,fun i t => (a.fits i t).mono (hle _)⟩
theorem Light.add (a : Light s g) (b : Light s r') (h : Large s) :
    Light s (fun i => g i+r' i) :=
  ⟨a.graph.add b.graph,fun i t => (a.fits i t).add (b.fits i t) h⟩
theorem Light.mul (a : Light s g) (b : Light s r') :
    Light s (fun i => g i*r' i) :=
  ⟨a.graph.mul b.graph,fun i t => (a.fits i t).mul (b.fits i t)⟩

theorem Light.bind {G : m.X → Open m} (a : Light s g) (j : ℕ) (e : Display s G) :
    Display s (fun i d τ σ => G i d τ (set σ j (τ (g i)))) := by
  apply (Display.all j ((Display.entry a.graph a.fits j).imp e)).congr
  intro i _ d τ σ
  simp only [set_self]
  exact ⟨fun b => b _ rfl,by rintro b _ rfl; exact b⟩

theorem Sentence.and (a : Sentence s F) (b : Sentence s G) :
    Sentence s (fun i d τ => F i d τ ∧ G i d τ) := by
  obtain ⟨p,h,t⟩ := a
  obtain ⟨q,k,u⟩ := b
  refine ⟨fun i => ng (im (p i) (ng (q i))),(WD.fixed _).cat
    ((WD.fixed _).cat (h.cat ((WD.fixed _).cat k))),?_⟩
  intro i e
  obtain ⟨A,f,v,l⟩ := t i e
  obtain ⟨B,g,w,r⟩ := u i e
  refine ⟨Form.conj A B,⟨f,g⟩,?_,fun _ _ _ => (Aux.sat_conj ..).trans (and_congr (l ..) (r ..))⟩
  dsimp only; rw [← v,← w]; rfl


end
end Rank.Gap

