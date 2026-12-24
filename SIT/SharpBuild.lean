import SIT.SharpCellCompact
import SIT.SharpCellWord

/-!
# Word-level interface for the description tape

A builder takes the raw slot index, the literal length and the tape. It
can expose an output word to any sharp test on definable words. This is
a definability requirement on a graph, without a quantifier over the
code of a variable word in the induction formula.
-/
namespace SIT.Sharp.Queue
open FragDef Semantics
variable {m : World} {Γ Δ : Ctx m.D} {σ : Val m.D} {x : Γ.X}
  {z sep n Z u c w i a p q k d : m.D} {K W : Test m.D} {L : Letters m.D}

abbrev Builder (m : World) := m.D → m.D → m.D → m.R.Word → Prop

def BuildDef (m : World) (Γ : Ctx m.D) (F : Γ.X → Builder m) :=
  ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {i a w : Fn Δ},
    Num m.O Δ i → Num m.O Δ a → Num m.O Δ w →
    ∀ {G : Δ.X → m.R.Word → Prop},
    (∀ {Θ : Ctx m.D} {r : Θ.X → Δ.X}, Ext Θ Δ r → ∀ {v : WFn m.h Θ},
      WordDef m Θ v → Pred m.O Θ (fun y => G (r y) (v y))) →
    Pred m.O Δ (fun y => ∃ v, F (s y) (i y) (a y) (w y) v ∧ G y v)

def BuildPrior (m : World) (z sep n : m.D) (K : Test m.D) (L : Letters m.D) (W : Test m.D)
    (Z u c : m.D) (F : Builder m) :=
  ∀ i a p q, Slot m.O z sep n K L W i a p q → ∀ w v,
    (∀ s d, ¬ m.O.le (m.O.mul c p) s →
      (Cell m.O Z u (m.O.mul c (m.O.succ n)) w s d ↔
        Cell m.O Z u (m.O.mul c (m.O.succ n)) v s d)) →
    ∀ b, F i a w b ↔ F i a v b

def BuildLiteral (m : World) (z : m.D) (K : Test m.D) (L : Letters m.D) (F : Builder m) :=
  ∀ i j a, K i a → K j a → Same m.O z L a i j →
    ∀ w b, F i a w b ↔ F j a w b

def OkDef (m : World) (Γ : Ctx m.D) (ok : Γ.X → Builder m) :=
  ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {i a w : Fn Δ} {v : WFn m.h Δ},
    Num m.O Δ i → Num m.O Δ a → Num m.O Δ w → WordDef m Δ v →
    Pred m.O Δ (fun y => ok (s y) (i y) (a y) (w y) (v y))

def Stored (m : World) (Z u n c : m.D) (ok : Builder m) (w i a p _q : m.D) :=
  ∃ v, CellWord m Z u (m.O.mul c (m.O.succ n)) w (m.O.mul c p)
    (m.O.mul c (m.O.succ a)) v ∧ ok i a w v

def Complete (m : World) (z sep n : m.D) (K : Test m.D) (L : Letters m.D) (W : Test m.D)
    (Z u c : m.D) (ok : Builder m) (w : m.D) :=
  ∀ i a p q, Slot m.O z sep n K L W i a p q → Stored m Z u n c ok w i a p q

def Constructible (m : World) (z sep n : m.D) (K : Test m.D) (L : Letters m.D) (W : Test m.D)
    (Z u c : m.D) (F ok : Builder m) :=
  ∀ w i a p q, Slot m.O z sep n K L W i a p q →
    Earlier m.O z sep n K L W (Stored m Z u n c ok w) p →
      ∃ v, F i a w v ∧ ok i a w v ∧ m.O.le (m.h.size v) (m.O.mul c (m.O.succ a)) ∧
        ∀ b, F i a w b → b = v

end SIT.Sharp.Queue
