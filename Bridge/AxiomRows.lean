import Bridge.AxiomArgs
import Bridge.ReplayUnion

/-! # Literal rows of a schematic axiom, with a standard width -/
namespace SIT.Sharp.Recast.Axiom
variable [View]
open FragDef FragModal Semantics Build
noncomputable section
variable {m : World} {Γ : Ctx m.D} {p a : m.R.Word} {W : List Nat}
  {d : Nat} {u : Data p d W} {s : Scheme} {z : Term → Bool}
  {ds : List F}

omit [View] in
theorem repeated (x : m.R.Word) (k : Nat) :
    ∃ y : m.R.Word, m.h.size y = m.R.mulFn (m.R.emb k) (m.h.size x) := by
  induction k with
  | zero =>
    refine ⟨m.stream.empty,?_⟩
    rw [size_empty,m.h.emb_zero,m.h.mul_eq,m.h.discrete.mul_comm,m.h.discrete.mul_zero]
  | succ k ih =>
    obtain ⟨y,e⟩ := ih
    exact ⟨y ⋄ x,by rw [size_cat,e,← m.R.add_emb,m.R.add_mul,m.R.one_mul]⟩

theorem literal_size {P : Type} {f : P → m.R.Word} (k : Nat)
    (hf : ∀ i, Bounded k a (f i)) (ds : List (Form P)) :
    m.O.le (m.h.size (Syntax.block f ds)) (Padded.width (Model.cost ds * (k+1)) a) := by
  obtain ⟨y,e⟩ := repeated a k
  have h (i) : m.M.le (f i).scale y.scale :=
    (size_le _ _).mp (by rw [e]; exact hf i)
  refine m.R.trans (Padded.block_size _ h ds) ?_
  rw [Padded.width,← m.R.mul_emb,m.h.mul_eq,m.h.discrete.mul_assoc,e]
  apply mul_l m.h
  rw [← m.R.add_emb,m.h.add_eq,m.h.emb_one,m.h.mul_eq]
  change m.O.le _ (m.O.mul (m.O.succ _) _)
  rw [succ_mul m.h]
  exact m.R.trans (add_r m.h (mul_l m.h _ (le_add m.h _ m.O.one)) _)
    (add_l m.h _ (m.h.discrete.one_le (m.h.discrete.succ_ne_zero _)))

def rows (u : Data p d W) (s : Scheme) (z : Term → Bool) (ds : List F) : Padded.Rows m :=
  fun _ a w => ∃ ρ, Hits s a ρ ∧ Flags s z ρ ∧ ∃ f, Args u s ρ f ∧ w = Syntax.block f ds

theorem fit (hs : s.good) (depth : 14 ≤ d) :
    Padded.Fits p (Model.cost ds * (rate W+1)) (rows u s z ds) := by
  rintro r a seg _ ⟨ρ,h,_,f,g,rfl⟩
  have b := (Args.sound hs h depth ⟨r,seg⟩ g).2.1
  rw [h.2.2.2.1] at b
  exact literal_size _ b ds

theorem unique (hs : s.good) : Padded.Unique p (rows u s z ds) := by
  rintro _ _ _ _ _ ⟨ρ,h,_,f,g,rfl⟩ ⟨σ,k,_,w,l,rfl⟩
  cases Hits.unique hs h k
  rw [g.unique l]

theorem reader (h : u.Readers Γ) : Padded.RowReader m Γ p (rows u s z ds) := by
  intro Δ r e t a _ ha _ P hp
  refine (Hits.bind (s := s) ha (Q := fun y ρ => Flags s z ρ ∧
    ∃ f, Args u s ρ f ∧ P y (Syntax.block f ds)) ?_).congr ?_
  · intro Θ j l ρ hρ
    apply (Flags.read hρ).and
    apply Args.bind (h.lift (e.comp l)) hρ (P := fun y f => P (j y) (Syntax.block f ds))
    intro Ξ _ k f hf
    exact hp (l.comp k) (WordDef.block hf ds)
  · intro y
    exact ⟨fun ⟨ρ,g,x,f,t,v⟩ => ⟨_,⟨ρ,g,x,f,t,rfl⟩,v⟩,
      fun ⟨_,⟨ρ,g,x,f,t,rfl⟩,v⟩ => ⟨ρ,g,x,f,t,v⟩⟩

end
end SIT.Sharp.Recast.Axiom
