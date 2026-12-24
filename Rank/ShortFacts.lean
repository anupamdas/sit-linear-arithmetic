import Rank.GroundTerms

/-!
# The finite semantic consequences of short proofs
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X}


open Form Sharp.Recast

open Classical in
def label (s x : m.X) := if Fits s x then number x else start m

theorem label_eq (h : Fits s x) : label s x = number x := if_pos h

theorem label_letters (h : Large s) : Letters s (label s) := by
  have e (x : m.X) : ∃ i, Fits s i ∧ label s x = number i := by
    unfold label
    split
    · next z => exact ⟨x,z,rfl⟩
    exact ⟨0,(tiny_zero _).fits,(number_zero _).symm⟩
  refine ⟨⟨h,?_,?_⟩,?_⟩ <;> intro i <;> obtain ⟨j,t,k⟩ := e i <;> rw [k]
  · exact number_tiny h t
  · exact number_form _
  exact number_vac h t

theorem label_point (h : Large s) (x : m.X) : Brief s (oneFor (label s x)) := by
  unfold label
  split
  · next t => exact certified h t
  exact start_point h

abbrev outer (d : Outside) : Engine := ⟨d.D,d.O,d.h,d.poly⟩
abbrev Y (d : Outside) := (outer d).X

abbrev Fact (m : Engine) := ∀ d : Outside, (m.X → Y d) → Prop

/-- An assertion about the values selected by the binary descriptions.
The finite statement supplying the implication can use any of the
descriptions. Every use of this definition requires an actual proof. -/
def Can (s : m.X) (F : Fact m) :=
  ∃ A : Form m.X, A.WF ∧ Told s (label s) A ∧
    ∀ (d : Outside) (τ : m.X → Y d) (σ : Val d.D), Aux.sat d.M (pin τ) σ A → F d τ

variable {F G H : Fact m}

theorem Can.make (w : A.WF) (p : Told s (label s) A)
    (e : ∀ (d : Outside) (τ : m.X → Y d) (σ : Val d.D),
      Aux.sat d.M (pin τ) σ A → F d τ) : Can s F := ⟨_,w,p,e⟩

theorem Can.use (h : Large s) (q : Can s F) (w : A.WF)
    (e : ∀ (d : Outside) (τ : m.X → Y d) (σ : Val d.D),
      F d τ → Aux.sat d.M (pin τ) σ A) : Told s (label s) A := by
  obtain ⟨B,b,p,g⟩ := q
  have a := label_letters h
  refine Told.mp (a.ground (label_point h) (A := imp B A) ⟨b,w⟩ ?_) p a.valid
  exact fun d τ σ u => e d τ σ (g d τ σ u)

theorem Can.map (p : Can s F) (e : ∀ d τ, F d τ → G d τ) : Can s G := by
  obtain ⟨A,a,p,t⟩ := p
  exact ⟨_,a,p,fun d τ σ k => e d τ (t d τ σ k)⟩

theorem Can.join (p : Can s F) (h : Large s) (q : Can s G) : Can s (fun d τ => F d τ ∧ G d τ) := by
  obtain ⟨A,a,v,t⟩ := p
  obtain ⟨B,b,w,u⟩ := q
  refine ⟨Form.conj A B,⟨a,b⟩,v.conj (label_letters h) a b w,?_⟩
  intro d τ σ l
  obtain ⟨x,y⟩ := (Aux.sat_conj ..).mp l
  exact ⟨t _ _ _ x,u _ _ _ y⟩

theorem Can.both (h : Large s) (p : Can s F) (q : Can s G)
    (k : ∀ d τ, F d τ → G d τ → H d τ) : Can s H :=
  (p.join h q).map fun d τ l => k d τ l.1 l.2

theorem Can.fixed (h : Large s) (g : ∀ d τ, F d τ) : Can s F := by
  have w : (Form.eq 0 0 : Form m.X).WF := trivial
  exact ⟨_,w,(label_letters h).validity w (fun _ _ _ => rfl),fun d τ _ _ => g d τ⟩

theorem Can.literal {a : Fm} (h : Large s) (p : Can s F) (w : a.WF)
    (e : ∀ d τ, F d τ → d.M.Valid a) : Brief s (Warp.std m a) := by
  have b := Can.use h p ((Aux.wf_embed (P := m.X) _).mpr w)
    (fun d τ σ t => (Aux.sat_embed ..).mpr (e d τ t σ))
  unfold Told write at b
  rwa [subst_embed,ink_std] at b


end
end Rank.Gap

