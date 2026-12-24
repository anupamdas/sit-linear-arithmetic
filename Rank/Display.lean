import Rank.ShortFacts

/-!
# Fixed displayed contexts over changing numerical parameters
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X}


open Form Sharp.Recast

abbrev Open (m : Engine) := ∀ d : Outside, (m.X → Y d) → Val d.D → Prop
def Shows (s : m.X) (G : Open m) (w : T m) :=
  ∃ A : Form m.X, A.WF ∧ write (label s) A=w ∧
    ∀ (d : Outside) (τ : m.X → Y d) (σ : Val d.D), Aux.sat d.M (pin τ) σ A ↔ G d τ σ

abbrev closed (F : Fact m) : Open m := fun d τ _ => F d τ

def Display (s : m.X) (H : m.X → Open m) :=
  ∃ w : m.X → T m, WD w ∧ ∀ i, Fits s i → Shows s (H i) (w i)

abbrev Sentence (s : m.X) (H : m.X → Fact m) :=
  Display s (fun i => closed (H i))

variable {F G : m.X → Open m}

theorem Shows.short {G : Fact m} (h : Large s) (e : Shows s (closed G) w) :
    Can s G ↔ Brief s w := by
  obtain ⟨A,a,rfl,g⟩ := e
  exact ⟨fun k => k.use h a (fun _ _ _ => (g _ _ _).mpr),
    fun t => Can.make a t (fun _ _ _ => (g _ _ _).mp)⟩

theorem Shows.imp {F G : Open m} (f : Shows s F p) (g : Shows s G q) :
    Shows s (fun d τ σ => F d τ σ → G d τ σ) (im p q) := by
  obtain ⟨A,a,rfl,u⟩ := f
  obtain ⟨B,b,rfl,v⟩ := g
  exact ⟨imp A B,⟨a,b⟩,rfl,fun _ _ _ => imp_congr (u ..) (v ..)⟩

theorem Display.congr (h : Display s F) (e : ∀ i, Fits s i → ∀ d τ σ,
    F i d τ σ ↔ G i d τ σ) : Display s G := by
  obtain ⟨w,a,b⟩ := h
  refine ⟨w,a,?_⟩
  intro i t
  obtain ⟨A,o,z,g⟩ := b i t
  exact ⟨A,o,z,fun _ _ _ => (g ..).trans (e i t ..)⟩

theorem Display.imp (f : Display s F) (g : Display s G) :
    Display s (fun i d τ σ => F i d τ σ → G i d τ σ) := by
  obtain ⟨p,h,a⟩ := f
  obtain ⟨q,k,b⟩ := g
  exact ⟨_,(WD.fixed _).cat (h.cat k),fun i e => (a i e).imp (b i e)⟩

theorem Display.all (j : ℕ) (f : Display s F) :
    Display s (fun i d τ σ => ∀ x, F i d τ (set σ j x)) := by
  obtain ⟨p,h,a⟩ := f
  refine ⟨fun i => al (letter m j) (p i),(WD.fixed _).cat ((WD.fixed _).cat h),?_⟩
  intro i t
  obtain ⟨A,k,v,z⟩ := a i t
  dsimp only; rw [← v]
  exact ⟨Form.all j A,k,rfl,fun d τ σ => forall_congr' (fun _ => z ..)⟩

theorem Display.basic {A : Fm} (a : A.WF) :
    Display s (fun _ d _ σ => d.M.sat σ A) := by
  refine ⟨_,WD.fixed (Warp.std m A),fun i _ => ⟨A.embed,(Aux.wf_embed _).mpr a,?_,
    fun _ _ _ => Aux.sat_embed ..⟩⟩
  rw [write,subst_embed,ink_std]

theorem Display.entry {g : m.X → m.X} (e : m.Dfn g)
    (f : ∀ i, Fits s i → Fits s (g i)) (j : ℕ) :
    Display s (fun i _ τ σ => σ j=τ (g i)) := by
  refine ⟨fun i => ptr j (number (g i)),?_,fun i b => ⟨hole (g i) j,trivial,?_,fun _ _ _ => Iff.rfl⟩⟩
  · have t := numerals e
    by_cases z : j=0
    · simpa only [ptr,if_pos z] using t
    simp only [ptr,if_neg z]
    exact (WD.fixed _).cat ((WD.fixed _).cat ((WD.fixed _).cat ((WD.fixed _).cat t)))
  rw [slot,label_eq (f _ b)]


end
end Rank.Gap

