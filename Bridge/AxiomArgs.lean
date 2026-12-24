import Bridge.AxiomRead

/-! # Unique sharp substitution arguments for each schematic line -/
namespace SIT.Sharp.Recast.Axiom
variable [View]
open Build FragDef
open Recast.Names (wrappedWord Valid)
noncomputable section
variable {m : World} {Γ : Ctx m.D} {p a v w : m.R.Word} {W : List Nat}
  {d : Nat} {u : Data p d W} {s : Scheme} {ρ f g : Env m} {i : Term}

def Arg (u : Data p d W) (ρ : Env m) (i : Term) (v : m.R.Word) :=
  if i.flag then u.get (ρ i) (wrappedWord W v) else u.name (ρ i) (wrappedWord W v)

def Args (u : Data p d W) (s : Scheme) (ρ f : Env m) :=
  ∃ v, Arg u ρ s.root v ∧ Gather s.root.subs (Arg u ρ) v f

theorem Arg.unique (h : Arg u ρ i v) (k : Arg u ρ i w) : v = w := by
  unfold Arg at h k
  split at h <;> rename_i e
  · rw [if_pos e] at k
    exact m.stream.leftCancel (u.single h k)
  · rw [if_neg e] at k
    exact m.stream.leftCancel (Recast.Names.Graph.functional u.names W h k)

theorem Args.unique (h : Args u s ρ f) (k : Args u s ρ g) : f = g := by
  obtain ⟨_,a,b,c⟩ := h
  obtain ⟨_,x,y,z⟩ := k
  funext i
  by_cases e : i ∈ s.root.subs
  · exact (b _ e).unique (y _ e)
  · rw [c _ e,z _ e,a.unique x]

def Sound (u : Data p d W) (s : Scheme) (ρ f : Env m) :=
  (∀ i, Valid (f i)) ∧ (∀ i, Bounded (rate W) (s.root.eval ρ) (f i)) ∧
  ∀ i ∈ s.root.subs, Known u ρ f i

theorem Args.make (u : Data p d W) (hs : s.good) (h : Hits s a ρ) (depth : 14 ≤ d)
    (line : m.stream.member p a) : ∃ f, Args u s ρ f ∧ Sound u s ρ f := by
  rw [← h.2.2.2.1] at line
  obtain ⟨g,vg,bg,kg⟩ := fill u hs h.2.1 depth line
  have r (i) (hi : i ∈ s.root.subs) : Arg u ρ i (g i) := by
    have e := (kg i hi).1
    rw [input,← h.2.2.2.2 _ hi] at e
    unfold Arg
    split at e <;> rename_i z
    · rw [if_pos z]
      exact e.2
    · rw [if_neg z]
      exact e.2
  let f := fun i => if i ∈ s.root.subs then g i else g s.root
  refine ⟨f,⟨_,r _ s.root.root_in,?_,fun _ hi => if_neg hi⟩,?_,?_,?_⟩
  · intro i hi
    simpa only [f,if_pos hi] using r i hi
  · intro i
    unfold f
    split <;> exact vg _
  · intro i
    unfold f
    split <;> exact bg _
  · intro i hi
    simpa only [Known,f,if_pos hi] using kg i hi

theorem Args.sound (hs : s.good) (h : Hits s a ρ) (depth : 14 ≤ d)
    (line : m.stream.member p a) (k : Args u s ρ f) : Sound u s ρ f := by
  obtain ⟨_,g,t⟩ := Args.make u hs h depth line
  rwa [k.unique g]

theorem Arg.bind (hr : u.Readers Γ) {z : Γ.X → Env m} (hz : CountedEnv m Γ z)
    (i : Term) {P : Γ.X → m.R.Word → Prop} (hp : OnWords m Γ P) :
    Pred m.O Γ (fun y => ∃ v, Arg u (z y) i v ∧ P y v) := by
  have e : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩
  by_cases g : i.flag
  · simp only [Arg,if_pos g]
    exact Binds.raw (N := fun _ => u.get) hr.get W e (hz i).toWordDef hp
  · simp only [Arg,if_neg g]
    exact Binds.raw (N := fun _ => u.name) hr.name W e (hz i).toWordDef hp

theorem Args.bind (hr : u.Readers Γ) {z : Γ.X → Env m} (hz : CountedEnv m Γ z)
    {P : Γ.X → Env m → Prop}
    (hp : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {f : Δ.X → Env m}, (∀ i, WordDef m Δ (fun y => f y i)) →
      Pred m.O Δ (fun y => P (r y) (f y))) :
    Pred m.O Γ (fun y => ∃ f, Args u s (z y) f ∧ P y f) := by
  refine (Arg.bind hr hz s.root (P := fun y v =>
    ∃ f, Gather s.root.subs (Arg u (z y)) v f ∧ P y f) ?_).congr ?_
  · intro Δ r e v hv
    apply gather (D := WordDef m) (fun {_ _ _ _} h g => h.lift g) s.root.subs hv
      (R := fun y => Arg u (z (r y))) (Q := fun y => P (r y))
    · intro i _ Θ t l G k
      exact Arg.bind (hr.lift (e.comp l)) (z := fun y => z (r (t y)))
        (fun i => (hz i).lift (e.comp l)) i k
    · exact fun {_ _} l {_} d => hp (e.comp l) d
  · intro y
    exact ⟨fun ⟨v,k,f,g,h⟩ => ⟨f,⟨v,k,g⟩,h⟩,fun ⟨f,⟨v,k,g⟩,h⟩ => ⟨v,k,f,g,h⟩⟩

end
end SIT.Sharp.Recast.Axiom
