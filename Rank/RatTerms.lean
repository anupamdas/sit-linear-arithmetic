import Rank.Quotients

/-!
# Graphs of rational expressions with floor and powers
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} 

namespace Carrier
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (V : Carrier m K)
  {x y a b c d u v : m.X} {j k : K} [Wide m]

def Graph (F : K → K) :=
  ∃ a b c : m.X → m.X, m.Dfn a ∧ m.Dfn b ∧ m.Dfn c ∧ (∀ x, 0 < c x) ∧
    ∀ x, F (V.val x) = (V.val (a x)-V.val (b x))/V.val (c x)

variable {V} {f g : K → K}

omit [Wide m] in
theorem Graph.id (V : Carrier m K) : V.Graph (fun j => j) :=
  ⟨_,_,_,(Part.id _).term,.const 0,.const 1,fun _ => zero_lt_one,fun x => by
    rw [V.zero,V.one,sub_zero,div_one]⟩

omit [Wide m] in
theorem Graph.const (V : Carrier m K) (k : K) : V.Graph (fun _ => k) := by
  obtain ⟨a,b,c,l,g⟩ := V.fraction k
  exact ⟨_,_,_,.const a,.const b,.const c,fun _ => l,fun _ => g⟩

omit [Wide m] in
theorem Graph.neg (h : V.Graph f) : V.Graph (fun j => -f j) := by
  obtain ⟨a,b,c,u,v,w,l,g⟩ := h
  exact ⟨_,_,_,v,u,w,l,fun x => by simp only [g,← neg_div,neg_sub]⟩

theorem Graph.add (h : V.Graph f) (j : V.Graph g) : V.Graph (fun z => f z + g z) := by
  obtain ⟨a,b,c,u,v,w,l,F⟩ := h
  obtain ⟨d,e,q,r,s,t,k,G⟩ := j
  refine ⟨_,_,_,(u.mul t).add (r.mul w),(v.mul t).add (s.mul w),w.mul t,
    fun x => mul_pos (l x) (k x),fun x => ?_⟩
  simp only [F,G,V.add,V.mul]
  rw [div_add_div _ _ (V.pos.mpr (l x)).ne' (V.pos.mpr (k x)).ne']
  congr 1
  ring

theorem Graph.sub (h : V.Graph f) (j : V.Graph g) : V.Graph (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

theorem Graph.mul (h : V.Graph f) (j : V.Graph g) : V.Graph (fun z => f z * g z) := by
  obtain ⟨a,b,c,u,v,w,l,F⟩ := h
  obtain ⟨d,e,q,r,s,t,k,G⟩ := j
  refine ⟨_,_,_,(u.mul r).add (v.mul s),(v.mul r).add (u.mul s),w.mul t,
    fun x => mul_pos (l x) (k x),fun x => ?_⟩
  simp only [F,G,V.add,V.mul,div_mul_div_comm]
  congr 1
  ring

theorem Graph.inv (h : V.Graph f) : V.Graph (fun z => (f z)⁻¹) := by
  obtain ⟨a,b,c,u,v,w,l,F⟩ := h
  let p x := if b x < a x then c x else 0
  let q x := if a x < b x then c x else 0
  let r x := if b x < a x then cutSub (a x) (b x) else
    if a x < b x then cutSub (b x) (a x) else 1
  have t : m.Dfn p := Dfn.split (v.lt u) w (Dfn.const _)
  have z : m.Dfn q := Dfn.split (u.lt v) w (Dfn.const _)
  have k : m.Dfn r := Dfn.split (v.lt u) (u.cutSub v)
    (Dfn.split (u.lt v) (v.cutSub u) (Dfn.const _))
  have diff_pos {i j : m.X} (g : j < i) :
      0 < cutSub i j ∧ V.val (cutSub i j) = V.val i - V.val j := by
    have e := congrArg V.val (cutSub_of_le g.le)
    rw [V.add] at e
    exact ⟨V.pos.mp (by linarith [V.lt.mpr g]),by linarith⟩
  refine ⟨p,q,r,t,z,k,?_,?_⟩
  · intro x; unfold r; split
    · exact (diff_pos ‹_›).1
    split
    · exact (diff_pos ‹_›).1
    exact zero_lt_one
  intro x
  dsimp only
  rw [F,inv_div]
  rcases lt_trichotomy (a x) (b x) with e|e|e
  · simp only [p,q,r,e,not_lt.mpr e.le,↓reduceIte,V.zero,zero_sub,(diff_pos e).2]
    rw [neg_div,← div_neg,neg_sub]
  · simp [p,q,r,e,V.zero,V.one]
  · simp [p,q,r,e,not_lt.mpr e.le,V.zero,(diff_pos e).2]

theorem Graph.le (h : V.Graph f) (j : V.Graph g) : m.E (fun x => f (V.val x) ≤ g (V.val x)) := by
  obtain ⟨a,b,c,u,v,w,l,F⟩ := h.sub j
  refine (u.le v).congr fun x => ?_
  dsimp only at F
  rw [← sub_nonpos (a := f (V.val x)) (b := g (V.val x)), F,div_le_iff₀ (V.pos.mpr (l x)),zero_mul,sub_nonpos,V.le]

theorem Graph.floor (h : V.Graph f) : V.Graph (fun z => V.fl (f z)) := by
  obtain ⟨a,b,c,u,v,w,l,F⟩ := h
  refine ⟨_,_,_,((u.add (v.mul w)).cutSub v).quot w,v,.const 1,fun _ => zero_lt_one,fun x => ?_⟩
  dsimp only
  rw [F,V.fl_ratio _ _ (l x),V.one,div_one]
  rfl

theorem Graph.exp (h : V.Graph f) : V.Graph (fun z => V.power (f z)) := by
  obtain ⟨a,b,c,u,v,w,l,F⟩ := h
  refine ⟨_,_,_,(((u.add (v.mul w)).cutSub v).quot w).twoPow,.const 0,v.twoPow,
    fun _ => twoPow_pos _,fun x => ?_⟩
  dsimp only
  rw [F,V.power_eq (V.fl_ratio _ _ (l x)),V.zero,sub_zero]
  rfl
end Carrier


end
end Rank.Engine

