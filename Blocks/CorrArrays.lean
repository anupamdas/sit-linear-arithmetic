import Blocks.CorrBase

namespace Blocks.Parser.Scope
open SIT SIT.FragBuss SIT.Semantics
variable {D : Type} {R : Ops D} {e : Scope R}
  {u v w z : Term} {a b c d : D} {f g : Query} {p q : Prop}
  {s : Term → Query} {t : D → Prop}

theorem mask {x y} (h : e.Block x y) :
    e.Num x.mask y.mask := h.tapes _

theorem table {x y} (h : e.Block x y) (c : Plain.Channel) :
    e.Num (x.table c) (y.table c) := h.tapes _

theorem groups {x y} (h : e.Block x y) (c : Plain.Channel) :
    e.Num (x.groups c) (y.groups c) := h.tapes _

theorem pages {x y} (h : e.Block x y) (c : Plain.Channel) :
    e.Num (x.pages c) (y.pages c) := h.tapes _

theorem state {x y} (h : e.Block x y) (s : Bool) (k : Nat) :
    e.Num (x.state s k) (y.state s k) := h.tapes _

theorem span (a : e.Num u b) (z : e.Num v c) :
    e.Cut ⟨u,v⟩ ⟨b,c⟩ := ⟨a,z⟩

theorem area {x y i j k l} (h : e.Block x y) (A : e.Num u a) (B : e.Num v b)
    (C : e.Num w c) (F : e.Num i j) (G : e.Num k l) :
    e.Area ⟨x,u,v,w,i,k⟩ ⟨y,a,b,c,j,l⟩ := ⟨h,A,B,C,F,G⟩

def VectorQ (e : Scope R) (x : Nat → Term) (y : Nat → D) :=
  ∀ i, e.Num (x i) (y i)

theorem VectorQ.lift {x y} (h : e.VectorQ x y) (z : D) :
    (e.enter z).VectorQ x y := fun i => (h i).lift _

theorem VectorQ.pushV {x y} (h : e.VectorQ x y) (z : e.Num u b) :
    e.VectorQ (push (L := written) u x) (push (L := model R) b y) := by
  rintro (_ | i)
  · exact z
  · exact h i

def EnvQ (e : Scope R) (x : Nat → Span written) (y : Nat → Span (model R)) :=
  ∀ i, e.Cut (x i) (y i)

theorem EnvQ.lift {x y} (h : e.EnvQ x y) (z : D) :
    (e.enter z).EnvQ x y := fun i => (h i).lift _

theorem env {x₀ x₁ y₀ y₁ z₀ z₁} (x : e.Cut x₀ x₁) (y : e.Cut y₀ y₁)
    (z : e.Cut z₀ z₁) : e.EnvQ (Span.env x₀ y₀ z₀) (Span.env x₁ y₁ z₁) := by
  rintro (_ | _ | i)
  · exact x
  · exact y
  · exact z

theorem split {u₀ u₁} (x : e.Cut u₀ u₁) (y : e.Num u b)
    {f : Span written → Span written → Query} {g : Span (model R) → Span (model R) → Prop}
    (h : ∀ v, (e.enter v).BoolQ (f ⟨u₀.start,.var e.n⟩ ⟨.var e.n,u₀.stop⟩)
      (g ⟨u₁.start,v⟩ ⟨v,u₁.stop⟩)) :
    e.BoolQ (u₀.split u f) (u₁.split b g) :=
  between y x.start x.stop h

theorem part {u₀ u₁} (x : e.Cut u₀ u₁) (y : e.Num u b)
    {f : Span written → Query} {g : Span (model R) → Prop}
    (h : ∀ v w, ((e.enter v).enter w).BoolQ (f ⟨.var e.n,.var (e.n+1)⟩) (g ⟨v,w⟩)) :
    e.BoolQ (u₀.part u f) (u₁.part b g) := by
  unfold Span.part
  apply between y x.start x.stop
  intro v
  exact between (y.lift v) (arg _ v) (x.stop.lift v) (h v)

theorem tail {u₀ u₁} (x : e.Cut u₀ u₁) : e.Cut u₀.tail u₁.tail :=
  span (succ x.start) x.stop

end Blocks.Parser.Scope

