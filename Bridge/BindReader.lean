import Bridge.BindRowBase

/-! # Sharp access to the operands and output of a guard-matrix proof -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open FragLengthGraph Build FragDef
noncomputable section
variable {m : World} {p : m.R.Word} {d : Nat} {W : List Nat} {Γ : Ctx m.D}
  {u : Data p d W} {z : Γ.X → Nat → m.R.Word} {v : WFn m.h Γ}

omit [View] in
theorem source_def (hz : ∀ i, WordDef m Γ (fun y => z y i)) (hv : WordDef m Γ v)
    (t : Tree) (i : P) : WordDef m Γ (fun y => source t (z y) (v y) i) := by
  rcases i with _|(_|r)
  · exact hv
  · exact (WordDef.word m Γ [.imp]).cat ((Tree.read_word hz t).cat hv)
  exact Tree.read_word hz r

theorem Arg.bind (hr : u.Readers Γ) (hz : ∀ i, WordDef m Γ (fun y => z y i)) (hv : WordDef m Γ v)
    (t : Tree) (i : P) {G : Γ.X → m.R.Word → Prop} (hg : OnWords m Γ G) :
    Pred m.O Γ (fun y => ∃ w, Arg u t (z y) (v y) i w ∧ G y w) := by
  have e : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩
  have src := source_def hz hv t i
  by_cases h : isForm i
  · simp only [Arg,if_pos h]
    exact Binds.raw (N := fun _ => u.get) hr.get W e src hg
  · simp only [Arg,if_neg h]
    exact Binds.raw (N := fun _ => u.name) hr.name W e src hg

theorem Values.bind (hr : u.Readers Γ) (hz : ∀ i, WordDef m Γ (fun y => z y i))
    (hv : WordDef m Γ v) (t : Tree) {Q : Γ.X → (P → m.R.Word) → Prop}
    (k : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {f : Δ.X → P → m.R.Word},
      (∀ i, WordDef m Δ (fun y => f y i)) → Pred m.O Δ (fun y => Q (r y) (f y))) :
    Pred m.O Γ (fun y => ∃ f, Values u t (z y) (v y) f ∧ Q y f) := by
  refine (Arg.bind hr hz hv t body (G := fun y w =>
    ∃ f, Gather (keys t) (Arg u t (z y) (v y)) w f ∧ Q y f) ?_).congr ?_
  · intro Δ r e w hw
    apply gather (D := WordDef m) (fun {_ _ _ _} h g => h.lift g) (keys t) hw
      (R := fun y => Arg u t (z (r y)) (v (r y))) (Q := fun y => Q (r y))
    · intro i _ Θ s g G hG
      exact Arg.bind (hr.lift (e.comp g)) (z := fun y => z (r (s y)))
        (fun i => (hz i).lift (e.comp g)) (hv.lift (e.comp g)) t i hG
    · exact fun {_ _} g {_} h => k (e.comp g) h
  · intro y
    exact ⟨fun ⟨w,a,f,g,h⟩ => ⟨f,⟨w,a,g⟩,h⟩,fun ⟨f,⟨w,a,g⟩,h⟩ => ⟨w,a,f,g,h⟩⟩

theorem Rows.defn (L : Library W) (hr : u.Readers Γ) {B : WFn m.h Γ} (hB : Counted m Γ B)
    {F : Γ.X → m.R.Word → Prop} (hF : Build.OnWords m Γ F) :
    Pred m.O Γ (fun y => ∃ w, Rows L u (B y) w ∧ F y w) := by
  refine ((Mark.marked_def lengthF d hr.input hB.toWordDef).and
    (First.bind hB (Q := fun y t ρ a => ∃ f, Values u t ρ a f ∧
      F y (Syntax.block f (L.guardRows t))) ?_)).congr ?_
  · intro t _ Δ r e ρ a hρ ha
    apply Values.bind (hr.lift e) hρ ha t
      (Q := fun y f => F (r y) (Syntax.block f (L.guardRows t)))
    intro Θ s g f hf
    exact hF (e.comp g) (WordDef.block hf _)
  · intro y
    constructor
    · rintro ⟨mark,t,ρ,a,first,f,v,h⟩
      exact ⟨_,⟨mark,t,ρ,a,first,f,v,rfl⟩,h⟩
    · rintro ⟨_,⟨mark,t,ρ,a,first,f,v,rfl⟩,h⟩
      exact ⟨mark,t,ρ,a,first,f,v,h⟩

end
end SIT.Sharp.Recast.Node.Bind
