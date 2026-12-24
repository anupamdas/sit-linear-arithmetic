import Rank.Boxed

/-!
# Elementary functions and their closure properties
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {f g : A → m.X} {P Q : A → Prop} {k n l x y z i j : m.X}


theorem Dfn.estimate (h : m.Dfn f) (b : m.X) :
    ∃ v : m.X, ∀ x, Cap b x → f x ≤ v := by
  obtain ⟨v,_,_,k⟩ := h b
  exact ⟨v,fun x c => (k x c).1⟩

theorem Dfn.graph (h : m.Dfn f) : m.E (fun x : A × m.X => f x.1 = x.2) := by
  intro b; obtain ⟨_,p,h,g⟩ := h b
  exact ⟨_,h,fun x c => (g x.1 c.1).2 x.2⟩

theorem Dfn.of_graph (w : ∀ b : m.X, ∃ v, ∀ x, Cap b x → f x ≤ v)
    (g : m.E (fun x : A × m.X => f x.1=x.2)) : m.Dfn f := by
  intro b; obtain ⟨v,hv⟩ := w b
  obtain ⟨p,h,g⟩ := g (b+v)
  refine ⟨v,_,((Local.last _).le (Local.fixed v)).and h,?_⟩
  intro x k
  refine ⟨hv x k,fun y => ?_⟩
  have d (u : y≤v) := g (x,y) ⟨Boxed.mono le_self_add k,u.trans le_add_self⟩
  exact ⟨fun ⟨t,e⟩ => (d t).mp e,by
    rintro rfl; exact ⟨hv x k,(d (hv x k)).mpr rfl⟩⟩

theorem E.some [Wide m] {r : A → m.X → Prop} {v : m.X}
    (h : m.E (fun x : A × m.X => r x.1 x.2)) :
    m.E (fun x => ∃ y, y ≤ v ∧ r x y) := by
  intro b; obtain ⟨p,h,g⟩ := h (b+v)
  refine ⟨_,(short v).ex (b := fun x y => p (x,y)) h,?_⟩
  intro x k
  exact exists_congr fun y => and_congr_right fun l =>
    g (x,y) ⟨Boxed.mono le_self_add k,l.trans le_add_self⟩

theorem Dfn.use [Wide m] (h : m.Dfn f) {r : A → m.X → Prop}
    (j : m.E (fun x : A × m.X => r x.1 x.2)) : m.E (fun x => r x (f x)) := by
  intro b; obtain ⟨v,w⟩ := h.estimate b
  obtain ⟨p,g,d⟩ := E.some (v := v) (r := fun x y => f x=y ∧ r x y) (h.graph.and j) b
  refine ⟨_,g,fun x c => (d x c).trans ?_⟩
  exact ⟨by rintro ⟨y,_,e,g⟩; exact e.symm ▸ g,fun k => ⟨_,w x c,rfl,k⟩⟩

theorem Dfn.test [Wide m] (h : m.Dfn f) (j : m.Dfn g) {r : m.X → m.X → Prop}
    (k : m.Scan (fun y : (A × m.X) × m.X => r y.1.2 y.2)) :
    m.E (fun x => r (f x) (g x)) :=
  h.use (r := fun x a => r a (g x))
    (j.lift.use (r := fun x b => r x.2 b) k.elem)

theorem Dfn.duo [Wide m] (h : m.Dfn f) (j : m.Dfn g) {r : m.X → m.X → m.X}
    (b : ∀ l u, ∃ v, ∀ x y, x ≤ l → y ≤ u → r x y ≤ v)
    (k : m.Local (fun y : ((A × m.X) × m.X) × m.X => r y.1.2 y.2)) :
    m.Dfn (fun x => r (f x) (g x)) := by
  apply Dfn.of_graph
  · intro t
    obtain ⟨l,hl⟩ := h.estimate t; obtain ⟨u,hu⟩ := j.estimate t
    obtain ⟨v,hv⟩ := b l u
    exact ⟨v,fun x z => hv _ _ (hl x z) (hu x z)⟩
  exact h.lift.use (r := fun z a => r a (g z.1) = z.2)
    (j.lift.lift.use (r := fun z d => r z.2 d = z.1.2) (k.eq (Local.last m).lift.lift).elem)

variable [Wide m]
theorem Dfn.add (h : m.Dfn f) (j : m.Dfn g) : m.Dfn (fun x => f x + g x) :=
  h.duo j (r := (·+·)) (fun l u => ⟨l+u,fun _ _ => add_le_add⟩) (by scanning)
theorem Dfn.mul (h : m.Dfn f) (j : m.Dfn g) : m.Dfn (fun x => f x * g x) :=
  h.duo j (r := (·*·)) (fun l u => ⟨l*u,fun _ _ a b => Blocks.Weak.mul_mono m.basic a b⟩) (by scanning)
theorem Dfn.msp (h : m.Dfn f) (j : m.Dfn g) :
    m.Dfn (fun x => m.R.msp (f x) (g x)) :=
  h.duo j (r := m.R.msp) (fun l _ => ⟨l,fun _ _ a _ =>
    (show m.R.msp _ _ ≤ _ from Blocks.Weak.msp_le m.basic _ _).trans a⟩) (by scanning)
theorem Dfn.half (h : m.Dfn f) : m.Dfn (fun x => m.R.half (f x)) :=
  h.duo h (r := fun a _ => m.R.half a)
    (fun l _ => ⟨l,fun _ _ a _ => (hle _).trans a⟩) (by scanning)
theorem Dfn.len (h : m.Dfn f) : m.Dfn (fun x => m.R.len (f x)) :=
  h.duo h (r := fun a _ => m.R.len a)
    (fun l _ => ⟨l,fun _ _ a _ => (lle_self _).trans a⟩) (by scanning)

theorem Dfn.le (h : m.Dfn f) (j : m.Dfn g) : m.E (fun x => f x ≤ g x) :=
  h.test j (r := (·≤·)) (by scanning)
theorem Dfn.lt (h : m.Dfn f) (j : m.Dfn g) : m.E (fun x => f x < g x) :=
  h.test j (r := (·<·)) (by scanning)
theorem Dfn.eq (h : m.Dfn f) (j : m.Dfn g) : m.E (fun x => f x = g x) :=
  h.test j (r := Eq) (by scanning)
theorem Dfn.bit (h : m.Dfn f) (j : m.Dfn g) : m.E (fun x => Sharp.Bit m.R (f x) (g x)) :=
  h.test j (r := Sharp.Bit m.R) (by scanning)


end
end Rank.Engine

