import SIT.SharpCountedCuts

/-! # Sharp formula recognition after attachment of the three count tapes -/
namespace SIT.Sharp
open FragDef Grammar Words
variable {m : World} {Γ : Ctx m.D} {x : WFn m.h Γ} {ts : List Tok}

theorem Summed.read (hs : Summed m Γ x ts) (hw : WordDef m Γ x)
    {A : Γ.X → m.D → Prop}
    (h : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num m.O Δ v → Pred m.O Δ (fun y => A (r y) (v y))) :
    Pred m.O Γ (fun y => A y (tallies.tally ts m (x y))) := by
  obtain ⟨z,hz,cap⟩ := hw.cap
  refine (hz.sharpEx (F := fun y v => v = tallies.tally ts m (x y) ∧ A y v) ?_).congr ?_
  · intro Δ r e v hv
    exact (hs e (hw.lift e) (fun _ => .refl _) hv).and (h e hv)
  intro y
  constructor
  · rintro ⟨_,_,rfl,t⟩
    exact t
  · intro t
    obtain ⟨_,_,law,v⟩ := (letters_test ts).law (x y).raw (size_bound (x y))
    exact ⟨_,m.R.trans (law.bound (m.R.refl _) v)
      (m.R.trans (size_bound _) (m.h.len_mono (cap _))),rfl,t⟩

namespace Counted

theorem observe (hx : Counted m Γ x) {A : Γ.X → m.D → m.D → Prop}
    (h : ∀ {Δ : Ctx m.D} {ρ : Δ.X → Γ.X}, Ext Δ Γ ρ → ∀ {u v : Fn Δ},
      Num m.O Δ u → Num m.O Δ v → Pred m.O Δ (fun i => A (ρ i) (u i) (v i))) :
    Pred m.O Γ (fun i => A i ((tallies.weight m).pos (x i)) ((tallies.weight m).neg (x i))) := by
  apply Summed.read hx.plus hx.toWordDef (A := fun i a =>
    A i (m.R.addFn a (tallies.tally three m (x i))) (tallies.tally leaf m (x i)))
  intro Δ ρ e a ha
  apply Summed.read (hx.lift e).extra (hx.toWordDef.lift e) (A := fun i b =>
    A (ρ i) (m.R.addFn (a i) b) (tallies.tally leaf m (x (ρ i))))
  intro Θ τ f b hb
  apply Summed.read (hx.lift (e.comp f)).minus (hx.toWordDef.lift (e.comp f)) (A := fun i c =>
    A (ρ (τ i)) (m.R.addFn (a (τ i)) (b i)) c)
  intro Ξ σ g c hc
  exact h (e.comp (f.comp g)) (Num.radd m.h (ha.lift (f.comp g)) (hb.lift g)) hc

theorem tree (hx : Counted m Γ x) :
    Pred m.O Γ (fun i => (tallies.weight m).Tree (x i)) := by
  refine Pred.congr (P := fun i => m.stream.clean (x i) ∧
    (tallies.weight m).neg (x i) = m.R.addFn ((tallies.weight m).pos (x i)) (m.R.emb 1) ∧
    ∀ p, Pref p (x i) → p ≠ x i → m.M.le ((tallies.weight m).neg p) ((tallies.weight m).pos p)) ?_
    (fun i => (Weight.tree_iff _ _).symm)
  apply hx.toWordDef.clean.and
  apply Pred.and
  · apply hx.observe (A := fun _ a b => b = m.R.addFn a (m.R.emb 1))
    exact fun {_ _} _ {_ _} ha hb => hb.eqS (Num.radd m.h ha (Num.emb m.h _ _))
  · apply hx.allPref
    intro Δ ρ e y hy
    apply (hy.toWordDef.eq (hx.toWordDef.lift e)).neg.imp
    exact hy.observe (A := fun _ a b => m.M.le b a) (fun {_ _} _ {_ _} ha hb => hb.leS ha)

theorem anyTag (ts : List Tok) {P : Γ.X → Tok → Prop}
    (h : ∀ t, Pred m.O Γ (fun i => P i t)) :
    Pred m.O Γ (fun i => ∃ t ∈ ts, P i t) := by
  induction ts with
  | nil => exact ((Num.zero m.O Γ).eqS (Num.zero m.O Γ)).neg.congr (by simp)
  | cons t ts ih => exact ((h t).or ih).congr (by simp)

theorem allInside (hx : Counted m Γ x) {P : Γ.X → m.R.Word → Prop}
    (h : ∀ {Δ : Ctx m.D} {ρ : Δ.X → Γ.X}, Ext Δ Γ ρ → ∀ {y : WFn m.h Δ}, Counted m Δ y →
      Pred m.O Δ (fun i => P (ρ i) (y i))) :
    Pred m.O Γ (fun i => ∀ y, Inside y (x i) → P i y) := by
  refine (hx.factor (P := fun i a => ¬P i a)
    (fun {_ _} e {_} hy => (h e hy).neg)).neg.congr ?_
  intro i
  simp [Inside,FragCheck.Pattern.Occurs,join]

theorem formHead (hx : Counted m Γ x) :
    Pred m.O Γ (fun i => Grammar.Head (x i)) := by
  unfold Grammar.Head
  apply anyTag (m := m)
  intro d
  refine (hx.cut (F := fun _ a _ => a = m.R.word [d]) ?_).congr ?_
  · intro Δ ρ e a u ha _
    exact ha.toWordDef.eq (.word _ _ _)
  · intro i
    exact ⟨fun ⟨_,u,e,h⟩ => ⟨u,h ▸ e⟩,fun ⟨u,e⟩ => ⟨_,u,e,rfl⟩⟩

theorem candidate (hx : Counted m Γ x) :
    Pred m.O Γ (fun i => tallies.candidate m (x i)) :=
  hx.tree.and hx.formHead

theorem args (bs : List Bool) (hx : Counted m Γ x) :
    Pred m.O Γ (fun i => Args (tallies.candidate m) bs (x i)) := by
  induction bs generalizing Γ with
  | nil => exact hx.toWordDef.eq (.empty m Γ)
  | cons b bs ih =>
    simp only [Args]
    apply hx.cut
    intro Δ ρ e a u ha hu
    refine Pred.and ?_ (ih hu)
    cases b
    · exact ha.toWordDef.isName
    · exact ha.candidate

theorem shape (hx : Counted m Γ x) :
    Pred m.O Γ (fun i => Shape (tallies.candidate m) (x i)) := by
  unfold Shape
  apply anyTag (m := m)
  intro d
  refine (hx.cut (F := fun _ a u => a = m.R.word [d] ∧
    Args (tallies.candidate m) (slots d) u) ?_).congr ?_
  · intro Δ ρ e a u ha hu
    exact (ha.toWordDef.eq (.word _ _ _)).and (hu.args _)
  · intro i
    constructor
    · rintro ⟨_,u,e,rfl,h⟩
      exact ⟨_,e,h⟩
    · rintro ⟨u,e,h⟩
      exact ⟨_,_,e,rfl,h⟩

theorem form (hx : Counted m Γ x) :
    Pred m.O Γ (fun i => tallies.form m (x i)) := by
  refine hx.candidate.and ?_
  apply hx.allInside
  intro Δ ρ e y hy
  exact hy.candidate.imp hy.shape

end Counted
end SIT.Sharp
