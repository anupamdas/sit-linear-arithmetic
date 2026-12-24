import Rank.Paint

/-!
# Reusing the level-zero compressed prefix count construction
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {n : m.X} {P : m.X → Prop}


/-- Values outside the index range are fixed to zero to simplify
composition. The defining graph, with the underlying tape as parameter,
is sharply bounded. No uniqueness is imposed on the underlying tape. -/
structure Ledger (m : Engine) (n : m.X) (P : m.X → Prop) where
  f : m.X → m.X
  small : Small n
  scan : m.Scan (fun x : m.X × m.X => f x.1 = x.2)
  bound : ∀ i, f i ≤ n
  init : f 0 = 0
  step : ∀ i, i < n → (P i ∧ f (i+1) = f i + 1) ∨ (¬P i ∧ f (i+1) = f i)

theorem Scan.reader (hp : m.Scan P) (z b r t w : m.X) :
    m.Scan (fun x : m.X × m.X => Sharp.Blocks.Reader m.R z b r t w P x.1 x.2) := by
  obtain ⟨s,d⟩ := hp
  refine ⟨[z,b,r,t,w]++s,?_⟩
  intro Γ u h e
  have hz := h.left z (by simp)
  have hb := h.left b (by simp)
  have hr := h.left r (by simp)
  have ht := h.left t (by simp)
  have hw := h.left w (by simp)
  have a : Sharp.TestDef m.R Γ (fun _ => P) :=
    fun {_ _} l {_} k => d _ _ (h.right.map l) k
  have k : Sharp.RuleDef m.R Γ (fun _ => Sharp.Blocks.Reader m.R z b r t w P) :=
    Sharp.Blocks.Reader.defn (P := fun _ => P) hz hb hr ht hw a
  exact k (s := id) ⟨le_rfl,fun t => t⟩ e.1 e.2

theorem Scan.prefix_law (h : m.Scan P) (u : m.Upper) (b : Small n) :
    ∃ F, m.Scan (fun x : m.X × m.X => F x.1 x.2) ∧ Sharp.PrefixLaw m.R n P F := by
  obtain ⟨z,l⟩ := b.succ
  obtain ⟨s,d⟩ := h
  obtain ⟨Γ,σ,x,hx,g⟩ := m.realize (z::s)
  have e := g z (by simp)
  have t : Sharp.TestDef m.R Γ (fun _ => P) :=
    fun {_ _} l {_} k => d _ _ ((show m.Contains Γ s from
      fun v j => g v (List.mem_cons_of_mem _ j)).map l) k
  obtain ⟨b,_,r,_,t,_,w,_,law⟩ := Sharp.compressedCount (P := fun _ => P) u hx e t
    (m := n) (le_self_add.trans l) (ne_of_gt (show 0 < m.R.len z by counting [nn n]))
  exact ⟨_,Scan.reader ⟨s,d⟩ z b r t w,law⟩

theorem Scan.ledger (h : m.Scan P) (u : m.Upper) (b : Small n) :
    Nonempty (Ledger m n P) := by
  obtain ⟨F,d,law⟩ := h.prefix_law u b
  let f (j : m.X) := if l : j ≤ n then (law.total j l).choose else 0
  have a (i : m.X) (l : i ≤ n) : F i (f i) := by
    rw [show f i = _ from dif_pos l]
    exact (law.total i l).choose_spec
  have k := (Local.first (A := m.X) m).le (.fixed n)
  refine ⟨f,b,?_,?_,law.unique (nn _) (a 0 (nn _)) law.zero,
    fun i l => law.step l (a _ l.le) (a _ (step l))⟩
  · apply ((k.and d).or (k.neg.and ((Local.last m).eq (Local.fixed 0)))).congr
    rintro ⟨i,j⟩
    change (i ≤ n ∧ F i j ∨ ¬i ≤ n ∧ j = 0) ↔ f i = j
    by_cases l : i ≤ n
    · simp only [l,true_and,not_true_eq_false,false_and,or_false]
      exact ⟨law.unique l (a i l),fun e => e ▸ a i l⟩
    · simp [l,f,eq_comm]
  · intro i
    by_cases l : i ≤ n
    · exact le_trans (law.bound l (a i l)) l
    · simp [f,l,nn]

namespace Ledger
variable (c : Ledger m n P)

theorem at_graph {A : Type} [Variables m A] {i v : A → m.X}
    (hi : m.Local i) (hv : m.Local v) : m.Scan fun x => c.f (i x) = v x :=
  c.scan.pair hi hv

theorem use {A : Type} [Variables m A] {i : A → m.X} (hi : m.Local i)
    {Q : A → m.X → Prop} (d : m.Scan (fun y : A × m.X => Q y.1 y.2)) :
    m.Scan fun x => Q x (c.f (i x)) := by
  have h := (c.at_graph (hi.lift (B := m.X)) (Local.last _)).and d
  exact (c.small.ex (b := fun x v => c.f (i x) = v ∧ Q x v) h).congr
    fun x => ⟨fun ⟨_,_,e,g⟩ => e.symm ▸ g,fun g => ⟨_,c.bound _,rfl,g⟩⟩

def Delta (i j x : m.X) := c.f i+x = c.f j

theorem delta {A : Type} [Variables m A] {i j v : A → m.X}
    (hi : m.Local i) (hj : m.Local j) (hv : m.Local v) :
    m.Scan fun x => c.Delta (i x) (j x) (v x) := by
  refine c.use hi (Q := fun x y => y+v x = c.f (j x)) ?_
  exact (c.at_graph hj.lift ((Local.last m).add hv.lift)).congr (fun _ => eq_comm)

end Ledger


end
end Rank.Engine

