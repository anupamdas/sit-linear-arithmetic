import Rank.Local

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {A B : Type} [Variables m A] [Variables m B]
  {f g : A → m.X} {p q : A → Prop}


theorem Scan.congr (h : m.Scan p) (r : ∀ a, p a ↔ q a) : m.Scan q :=
  (funext (fun a => propext (r a)) : p = q) ▸ h

theorem Scan.neg (h : m.Scan p) : m.Scan (fun a => ¬p a) := by
  obtain ⟨s,h⟩ := h
  exact ⟨s,fun Γ u c k => (h Γ u c k).neg⟩

theorem Scan.imp (h : m.Scan p) (j : m.Scan q) :
    m.Scan (fun a => p a → q a) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,j⟩ := j
  exact ⟨s++t,fun Γ u c k => (h Γ u c.left k).imp (j Γ u c.right k)⟩

theorem Scan.iff (h : m.Scan p) (j : m.Scan q) :
    m.Scan (fun a => p a ↔ q a) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,j⟩ := j
  exact ⟨s++t,fun Γ u c k => (h Γ u c.left k).iff (j Γ u c.right k)⟩

theorem Scan.and (h : m.Scan p) (j : m.Scan q) :
    m.Scan (fun a => p a ∧ q a) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,j⟩ := j
  exact ⟨s++t,fun Γ u c k => (h Γ u c.left k).and (j Γ u c.right k)⟩

theorem Scan.or (h : m.Scan p) (j : m.Scan q) :
    m.Scan (fun a => p a ∨ q a) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,j⟩ := j
  exact ⟨s++t,fun Γ u c k => (h Γ u c.left k).or (j Γ u c.right k)⟩

theorem Scan.prop (p : Prop) : m.Scan (fun _ : A => p) := by
  have h := (Local.fixed (A := A) (m := m) 0).eq (.fixed 0)
  by_cases t : p
  · exact h.congr (by simp [t])
  · exact h.neg.congr (by simp [t])

theorem Local.lt (h : m.Local f) (j : m.Local g) : m.Scan (fun x => f x < g x) :=
  (j.le h).neg

theorem Local.ne (h : m.Local f) (j : m.Local g) : m.Scan (fun x => f x ≠ g x) :=
  (h.eq j).neg

theorem Scan.pre {s : m.X → Prop} (h : m.Scan s) (j : m.Local f) :
    m.Scan (fun x => s (f x)) := by
  obtain ⟨t,h⟩ := h
  obtain ⟨r,j⟩ := j
  exact ⟨t++r,fun Γ u c k => h Γ _ c.left (j Γ u c.right k)⟩

theorem Scan.pair {s : m.X × m.X → Prop} (h : m.Scan s) (i : m.Local f) (j : m.Local g) :
    m.Scan (fun x => s (f x,g x)) := by
  obtain ⟨t,h⟩ := h
  obtain ⟨r,i⟩ := i
  obtain ⟨b,j⟩ := j
  exact ⟨t++(r++b),fun Γ u c k =>
    h Γ (fun x => (f (u x),g (u x))) c.left ⟨i Γ u c.right.left k,j Γ u c.right.right k⟩⟩

variable {b : A → m.X → Prop}

theorem Local.all (h : m.Local f) (j : m.Scan (fun y : A × m.X => b y.1 y.2)) :
    m.Scan (fun x => ∀ w, w ≤ m.R.len (f x) → b x w) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,j⟩ := j
  refine ⟨s++t,?_⟩
  intro Γ u c k
  apply (h Γ u c.left k).sharpAll (F := fun y => b (u y))
  intro Δ r e v hv
  exact j Δ (fun x => (u (r x),v x)) (c.right.map e) ⟨Variables.ext e k,hv⟩

theorem Local.ex (h : m.Local f) (j : m.Scan (fun y : A × m.X => b y.1 y.2)) :
    m.Scan (fun x => ∃ w, w ≤ m.R.len (f x) ∧ b x w) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,j⟩ := j
  refine ⟨s++t,?_⟩
  intro Γ u c k
  apply (h Γ u c.left k).sharpEx (F := fun y => b (u y))
  intro Δ r e v hv
  exact j Δ (fun x => (u (r x),v x)) (c.right.map e) ⟨Variables.ext e k,hv⟩

def Small (x : m.X) : Prop := ∃ a : m.X, x ≤ m.R.len a

theorem length_small (x : m.X) : Small (m.R.len x) := ⟨x,le_rfl⟩

theorem Small.mono {x y : m.X} (h : Small x) (e : y ≤ x) : Small y :=
  let ⟨w,d⟩ := h
  ⟨w,e.trans d⟩

theorem Small.all {n : m.X} (h : Small n)
    (j : m.Scan (fun y : A × m.X => b y.1 y.2)) :
    m.Scan (fun x => ∀ w, w ≤ n → b x w) := by
  obtain ⟨a,g⟩ := h
  have k := ((Local.last (A := A) m).le (.fixed n)).imp j
  exact ((Local.fixed a).all (b := fun x w => w ≤ n → b x w) k).congr
    (fun x => ⟨fun t w hw => t w (hw.trans g) hw, fun t w _ => t w⟩)

theorem Small.ex {n : m.X} (h : Small n)
    (j : m.Scan (fun y : A × m.X => b y.1 y.2)) :
    m.Scan (fun x => ∃ w, w ≤ n ∧ b x w) := by
  obtain ⟨a,g⟩ := h
  have k := ((Local.last (A := A) m).le (.fixed n)).and j
  exact ((Local.fixed a).ex (b := fun x w => w ≤ n ∧ b x w) k).congr
    (fun x => ⟨fun ⟨w,_,t⟩ => ⟨w,t⟩, fun ⟨w,l,h⟩ => ⟨w,l.trans g,l,h⟩⟩)

theorem Small.all_lt {n : m.X} (h : Small n)
    (j : m.Scan (fun y : A × m.X => b y.1 y.2)) :
    m.Scan (fun x => ∀ w, w < n → b x w) :=
  (h.all (b := fun x w => w < n → b x w)
    (((Local.last m).lt (.fixed n)).imp j)).congr (fun _ =>
      ⟨fun g w k => g w k.le k,fun g w _ => g w⟩)

theorem Small.ex_lt {n : m.X} (h : Small n)
    (j : m.Scan (fun y : A × m.X => b y.1 y.2)) :
    m.Scan (fun x => ∃ w, w < n ∧ b x w) :=
  (h.ex (b := fun x w => w < n ∧ b x w)
    (((Local.last m).lt (.fixed n)).and j)).congr
    (fun _ => ⟨fun ⟨w,_,g⟩ => ⟨w,g⟩,fun ⟨w,k,g⟩ => ⟨w,k.le,k,g⟩⟩)

theorem Scan.every {I : Type} (l : List I) {P : A → I → Prop}
    (h : ∀ i ∈ l, m.Scan (fun a => P a i)) : m.Scan (fun a => ∀ i ∈ l, P a i) := by
  induction l with
  | nil => simp only [List.not_mem_nil, false_implies, implies_true]
           exact Scan.prop True
  | cons v l ih =>
    simp only [List.forall_mem_cons] at h ⊢
    exact h.1.and (ih h.2)

theorem Scan.any {I : Type} (l : List I) {P : A → I → Prop}
    (h : ∀ i ∈ l, m.Scan (fun a => P a i)) : m.Scan (fun a => ∃ i ∈ l, P a i) :=
  ((Scan.every l (P := fun a i => ¬P a i) (fun i e => (h i e).neg)).neg).congr
    (by simp)


end
end Rank.Engine

