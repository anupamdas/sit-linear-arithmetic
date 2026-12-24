import SIT.SharpReader
import SIT.SharpTrace
import SIT.SharpFill

/-!
# Records for a crowded-half search

One record has two tables of J counts, a padding slot and two endpoint
slots. The branch test is read directly from the completed left table.
The previously selected count at level t+1 is obtained by reusing the
same branch test at t. No table is copied.
-/
namespace SIT.Sharp.Split
open FragBuss FragDef

structure Plan {D : Type} (_R : Ops D) where
  z : D
  pad : D
  m : D
  k : D
  b : D
  r : D
  J : D
  map : D → D → Prop

namespace Plan
variable {D : Type} {R : Ops D} (p : Plan R)

def ell := R.len (R.len p.z)
def loc := R.succ (R.add p.J p.J)
def width := R.succ (R.succ p.loc)
def tape (w : D) := Row R p.pad (R.mul p.ell p.width) w
def base (t : D) := R.mul t p.width

def off (right : Bool) : D := if right then p.J else R.zero
def xlo (R : Ops D) (right : Bool) (a b : D) := if right then middle R a b else a
def xhi (R : Ops D) (right : Bool) (a b : D) := if right then b else middle R a b

def line (right : Bool) (w t i c : D) :=
  (i = R.zero ∧ c = R.zero) ∨
  (i ≠ R.zero ∧ R.le i p.J ∧ p.tape w (R.add (p.base t) (R.add (p.off right) i)) c)

def ends (w t a b : D) :=
  (t = R.zero ∧ a = R.zero ∧ b = p.k) ∨ (∃ s, R.le s (R.len p.z) ∧ R.succ s = t ∧
    p.tape w (R.succ (R.add (p.base s) p.loc)) a ∧
    p.tape w (R.succ (R.add (p.base s) (R.succ p.loc))) b)

def predicate (right : Bool) (a b : D) :=
  hit R p.z p.map (xlo R right a b) (xhi R right a b)
def part (right : Bool) (a b : D) :=
  Blocks.Part R p.z p.b p.r (p.predicate right a b)

def load (right : Bool) (w t a b : D) :=
  Blocks.Read R p.z p.b (p.part right a b) (p.line right w t)

def counts (right : Bool) (w t i c : D) :=
  ∃ a, R.le a (R.len p.z) ∧ ∃ b, R.le b (R.len p.z) ∧ p.ends w t a b ∧
    p.load right w t a b i c

def left (w t a b : D) :=
  ∃ c, R.le c (R.len p.z) ∧ p.load false w t a b p.m c ∧ ¬ R.le (R.add a c) (middle R a b)

def current (w t i c : D) :=
  (t = R.zero ∧ c = i) ∨ ∃ s, R.le s (R.len p.z) ∧ R.succ s = t ∧
    ∃ a, R.le a (R.len p.z) ∧ ∃ b, R.le b (R.len p.z) ∧ p.ends w s a b ∧
      ((p.left w s a b ∧ p.load false w s a b i c) ∨
       (¬p.left w s a b ∧ p.load true w s a b i c))

def write (right : Bool) (w t j a b d : D) :=
  ∃ i, R.le i (R.len p.z) ∧ ¬R.le p.J i ∧ j = R.add (p.off right) i ∧
    ∃ c, R.le c (R.len p.z) ∧ p.line right w t i c ∧
      Blocks.Next R p.z p.b (p.part right a b) i c d

def adjust (w t j a b d : D) :=
  (j = p.loc ∧ ((p.left w t a b ∧ d = a) ∨ (¬p.left w t a b ∧ d = middle R a b))) ∨
  (j = R.succ p.loc ∧ ((p.left w t a b ∧ d = middle R a b) ∨ (¬p.left w t a b ∧ d = b)))

def action (t j w d : D) :=
  ∃ a, R.le a (R.len p.z) ∧ ∃ b, R.le b (R.len p.z) ∧ p.ends w t a b ∧
    (p.write false w t j a b d ∨ p.write true w t j a b d ∨ p.adjust w t j a b d)

structure Def (R : Ops D) (Γ : Ctx D) (P : Γ.X → Plan R) : Prop where
  z : Num R Γ (fun x => (P x).z)
  pad : Num R Γ (fun x => (P x).pad)
  m : Num R Γ (fun x => (P x).m)
  k : Num R Γ (fun x => (P x).k)
  b : Num R Γ (fun x => (P x).b)
  r : Num R Γ (fun x => (P x).r)
  J : Num R Γ (fun x => (P x).J)
  map : RuleDef R Γ (fun x => (P x).map)

theorem Def.lift {Γ Δ : Ctx D} {P : Γ.X → Plan R} (h : Def R Γ P) {s : Δ.X → Γ.X}
    (e : Ext Δ Γ s) : Def R Δ (fun y => P (s y)) :=
  ⟨h.z.lift e,h.pad.lift e,h.m.lift e,h.k.lift e,h.b.lift e,h.r.lift e,h.J.lift e,fun {_ _} f {_ _} => h.map (e.comp f)⟩

end Plan
end SIT.Sharp.Split
