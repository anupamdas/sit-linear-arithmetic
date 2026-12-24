import SIT.SharpScriptGrid
import SIT.SharpGridDynamic

/-!
# Composing certificate bands

A band occupies a given interval in a larger script. A grid has a final
empty slot for any unused area, allowing either a single word or a grid
to pass its right boundary to the next band without any case split on
the amount of padding. The reader handles parameters varying by record.
-/
namespace SIT.Sharp.Padded
open FragDef Semantics
variable {m : World} {Γ Δ : Ctx m.D}

def one (m : World) (a b : m.D) (v : m.R.Word) : Script m :=
  fun i j u => i = a ∧ j = b ∧ u = v

def group (m : World) (a b n w : m.D) (T : m.D → m.R.Word → Prop) : Script m :=
  union (grid m a n w T) (one m (m.O.add a (m.O.mul n w)) b m.stream.empty)

structure Band (m : World) (a b : m.D) (T : Script m) : Prop where
  le : m.O.le a b
  layout : Layout m b T
  after : ∀ {i j v}, T i j v → m.O.le a i

section
variable {a b c n w : m.D} {L R : Script m} {v : m.R.Word} {T : m.D → m.R.Word → Prop}

theorem Band.one (fits : m.O.le (m.O.add a (m.h.size v)) b) : Band m a b (one m a b v) := by
  refine ⟨m.R.trans (le_add m.h ..) fits,⟨?_,?_,?_⟩,?_⟩
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩
    exact fits
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩
    exact m.R.refl _
  · rintro _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
    exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  · rintro _ _ _ ⟨rfl,rfl,rfl⟩
    exact m.R.refl _

theorem Band.empty (le : m.O.le a b) : Band m a b (Padded.one m a b m.stream.empty) := by
  apply Band.one
  rwa [size_empty,m.h.emb_zero,m.h.discrete.add_zero]

theorem Band.join (h : Band m a b L) (g : Band m b c R) : Band m a c (union L R) :=
  ⟨m.R.trans h.le g.le, h.layout.join g.layout g.le g.after,
    fun {_ _ _} e => e.elim h.after (fun x => m.R.trans h.le (g.after x))⟩

theorem Band.group (plan : GridTape.Plan m n w T) (fits : m.O.le (m.O.add a (m.O.mul n w)) b) :
    Band m a b (group m a b n w T) :=
  Band.join ⟨le_add m.h ..,grid_layout plan a,fun {_ _ _} x => grid_after x⟩ (Band.empty fits)
end

def Dynamic (m : World) (Γ : Ctx m.D) (T : Γ.X → Script m) :=
  ∀ {Δ : Ctx m.D} {f : Δ.X → Γ.X}, Ext Δ Γ f →
    ∀ {F : Δ.X → m.D → m.D → m.R.Word → Prop},
      (∀ {Θ : Ctx m.D} {g : Θ.X → Δ.X}, Ext Θ Δ g →
        ∀ {i j : Fn Θ} {v : WFn m.h Θ}, Num m.O Θ i → Num m.O Θ j → WordDef m Θ v →
          Pred m.O Θ (fun y => F (g y) (i y) (j y) (v y))) →
      Pred m.O Δ (fun y => ∃ i j v, T (f y) i j v ∧ F y i j v)

variable {a b n w z : Fn Γ} {v : WFn m.h Γ} {L R : Γ.X → Script m}
    {T : Γ.X → m.D → m.R.Word → Prop}

theorem Dynamic.lift (h : Dynamic m Γ L) {r : Δ.X → Γ.X} (e : Ext Δ Γ r) :
    Dynamic m Δ (fun y => L (r y)) := fun {_ _} f => h (e.comp f)

theorem Dynamic.join (h : Dynamic m Γ L) (g : Dynamic m Γ R) :
    Dynamic m Γ (fun y => union (L y) (R y)) := by
  intro Δ _ e F f
  refine ((h e (F := F) f).or (g e (F := F) f)).congr ?_
  intro y
  constructor
  · rintro (⟨i,j,v,a,b⟩|⟨i,j,v,a,b⟩)
    · exact ⟨i,j,v,Or.inl a,b⟩
    · exact ⟨i,j,v,Or.inr a,b⟩
  · rintro ⟨i,j,v,a|a,b⟩
    · exact Or.inl ⟨i,j,v,a,b⟩
    · exact Or.inr ⟨i,j,v,a,b⟩

theorem Dynamic.one (ha : Num m.O Γ a) (hb : Num m.O Γ b) (hv : WordDef m Γ v) :
    Dynamic m Γ (fun y => one m (a y) (b y) (v y)) := by
  intro Δ r e F hF
  let g : Ext Δ Δ id := ⟨Nat.le_refl _,fun x => x⟩
  refine (hF g (ha.lift e) (hb.lift e) (hv.lift e)).congr ?_
  intro y
  constructor
  · exact fun h => ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩
  · rintro ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩
    exact h

theorem Dynamic.grid (hz : Num m.O Γ z) (ha : Num m.O Γ a)
    (hn : Num m.O Γ n) (hw : Num m.O Γ w)
    (small : ∀ y, m.O.le (n y) (m.O.len (z y))) (reader : GridTape.Dynamic m Γ T) :
    Dynamic m Γ (fun y => grid m (a y) (n y) (w y) (T y)) := by
  intro Δ r e F hF
  let lo := fun y s => m.O.add (a (r y)) (m.O.mul s (w (r y)))
  refine ((hz.lift e).sharpEx (F := fun y s => m.R.LT s (n (r y)) ∧
    ∃ v, T (r y) s v ∧ F y (lo y s) (lo y (m.O.succ s)) v) ?_).congr ?_
  · intro Θ g b s hs
    let h := e.comp b
    apply ((hn.lift h).leS hs).neg.and
    apply reader h hs (F := fun y v => F (g y) (lo (g y) (s y)) (lo (g y) (m.O.succ (s y))) v)
    intro Ψ _ l v hv
    have left := (ha.lift h).add (hs.mul (hw.lift h))
    have right := (ha.lift h).add (hs.succ.mul (hw.lift h))
    exact hF (b.comp l) (left.lift l) (right.lift l) hv
  · intro y
    constructor
    · rintro ⟨s,_,lt,v,t,g⟩
      exact ⟨_,_,v,⟨s,lt,t,rfl,rfl⟩,g⟩
    · rintro ⟨_,_,v,⟨s,lt,t,rfl,rfl⟩,g⟩
      exact ⟨s,m.R.trans (m.R.le_of_lt lt) (small (r y)),lt,v,t,g⟩

theorem Dynamic.group (hz : Num m.O Γ z) (ha : Num m.O Γ a) (hb : Num m.O Γ b)
    (hn : Num m.O Γ n) (hw : Num m.O Γ w)
    (small : ∀ y, m.O.le (n y) (m.O.len (z y))) (reader : GridTape.Dynamic m Γ T) :
    Dynamic m Γ (fun y => group m (a y) (b y) (n y) (w y) (T y)) := by
  unfold Padded.group
  apply Dynamic.join
  · exact Dynamic.grid hz ha hn hw small reader
  · exact Dynamic.one (ha.add (hn.mul hw)) hb (WordDef.empty m Γ)

end SIT.Sharp.Padded
