import SIT.SharpChildren

/-! # Fixed-depth selection of literal formula words from printed lines -/
namespace SIT.Sharp.Mark
open FragDef Words Grammar FragCheck.Pattern
open FragTable (Path paths mem_paths)
noncomputable section
variable {m : World} {Γ : Ctx m.D} {a b c p : m.R.Word}
    {s t : Path} {i : Bool} {d : Nat}

def pick : Path → m.R.Word → m.R.Word → Prop
  | [], a, b => a = b
  | i :: s, a, b => ∃ u, child i a u ∧ pick s u b

theorem pick_unique (h : pick s a b) (g : pick s a c) : b = c := by
  induction s generalizing a with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons i s ih =>
    obtain ⟨x,hx,hb⟩ := h
    obtain ⟨y,hy,hc⟩ := g
    cases child_unique hx hy
    exact ih hb hc

theorem pick_inside (h : pick s a b) : Occurs m.stream b a := by
  induction s generalizing a with
  | nil =>
    cases (show a = b from h)
    exact .self _ _
  | cons i s ih =>
    obtain ⟨_,hx,hb⟩ := h
    exact (ih hb).trans (child_inside hx)

theorem pick_form (ha : tallies.form m a) (h : pick s a b) : tallies.form m b := by
  induction s generalizing a with
  | nil => exact (show a = b from h) ▸ ha
  | cons i s ih =>
    obtain ⟨_,hx,hb⟩ := h
    exact ih (child_form hx) hb

theorem pick_append (h : pick s a b) (g : pick t b c) : pick (s ++ t) a c := by
  induction s generalizing a with
  | nil => exact (show a = b from h).symm ▸ g
  | cons i s ih =>
    obtain ⟨u,hu,hb⟩ := h
    exact ⟨u,hu,ih hb⟩

theorem pick_child (h : pick s a b) (e : child i b c) : pick (s ++ [i]) a c :=
  pick_append h ⟨c,e,rfl⟩

theorem pick_def (s : Path) {a b : WFn m.h Γ} (ha : Counted m Γ a) (hb : WordDef m Γ b) :
    Pred m.O Γ (fun x => pick s (a x) (b x)) := by
  induction s generalizing Γ with
  | nil => exact ha.toWordDef.eq hb
  | cons i s ih =>
    refine (ha.factor (P := fun x u => child i (a x) u ∧ pick s u (b x)) ?_).congr ?_
    · intro Δ r e u hu
      exact (child_def i (ha.lift e) hu).and (ih hu (hb.lift e))
    intro x
    exact ⟨fun ⟨u,_,h,g⟩ => ⟨u,h,g⟩,fun ⟨u,h,g⟩ => ⟨u,child_inside h,h,g⟩⟩

def base (p : m.R.Word) (d : Nat) (b : m.R.Word) :=
  ∃ s ∈ paths d, ∃ r a, m.stream.segment p r a ∧ pick s a b

theorem root (d : Nat) (h : m.stream.member p a) : base p d a := by
  obtain ⟨r,hr⟩ := h
  exact ⟨[],mem_paths.mpr (Nat.zero_le _),r,a,hr,rfl⟩

theorem base_more {k : Nat} (h : base p d a) (le : d ≤ k) : base p k a := by
  obtain ⟨s,hs,r,u,h,g⟩ := h
  exact ⟨s,mem_paths.mpr (Nat.le_trans (mem_paths.mp hs) le),r,u,h,g⟩

theorem base_pick (h : base p d a) (g : pick s a b) : base p (d + s.length) b := by
  obtain ⟨t,ht,r,u,hr,ha⟩ := h
  refine ⟨t ++ s,mem_paths.mpr ?_,r,u,hr,pick_append ha g⟩
  rw [List.length_append]
  exact Nat.add_le_add_right (mem_paths.mp ht) _

theorem base_child (h : base p d a) (g : child i a b) : base p (d+1) b :=
  base_pick (s := [i]) h ⟨b,g,rfl⟩

theorem base_inside (h : base p d a) : Occurs m.stream a p := by
  obtain ⟨_,_,r,u,⟨_,_,v,e⟩,g⟩ := h
  exact (pick_inside g).trans ⟨r,_,by rw [e,m.stream.assoc,m.stream.assoc]⟩

theorem choices (ss : List Path) {P : Γ.X → Path → Prop}
    (h : ∀ t, Pred m.O Γ (fun i => P i t)) :
    Pred m.O Γ (fun i => ∃ t ∈ ss, P i t) := by
  induction ss with
  | nil => exact ((Num.zero m.O Γ).eqS (Num.zero m.O Γ)).neg.congr (by simp)
  | cons t ts ih => exact ((h t).or ih).congr (by simp)

theorem base_def (d : Nat) {p a : WFn m.h Γ} (hp : Counted m Γ p) (ha : WordDef m Γ a) :
    Pred m.O Γ (fun x => base (p x) d (a x)) := by
  unfold base
  apply choices (m := m)
  intro s
  refine (hp.eachSegment (F := fun x _ b => ¬pick s b (a x))
    (fun {_ _} e {_ _} _ hb => (pick_def s hb (ha.lift e)).neg)).neg.congr ?_
  intro x
  simp

end
end SIT.Sharp.Mark
