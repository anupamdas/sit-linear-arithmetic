import Bridge.Constructible
import SIT.SharpBuildTape
import Bridge.BuildNames
import Bridge.NodeLayout

/-! # What an accepted description table supplies for each retained word -/
namespace SIT.Sharp.Recast.Build
variable [View]
noncomputable section
open FragDef FragLengthGraph Slots
open FragNode (Layout)
variable {m : World} {p a b : m.R.Word} {L : Layout} {N : Map m}
  {d C : Nat} {z t Z c w : m.D}

abbrev Filled (L : Layout) (N : Map m) (p : m.R.Word) (d : Nat) (z t Z c w : m.D) :=
  Queue.Complete m z (m.R.emb 16) (cells p d) (lengths m (slots p d)) (letters m (slots p d))
    (scan m (cells p d) t z) Z (m.R.emb 16) c (ok L N p d z t Z c) w

omit [View] in
theorem Filled.lookup (f : Filled L N p d z t Z c w) (tape : Tape p d z t)
    (h : Mark.retained lengthF p d a) : ∃ b, Lookup p d z t Z c w a b := by
  obtain ⟨i,k⟩ := retained h
  have hlen : lengths m (slots p d) i (m.h.size a) := ⟨a,k,rfl⟩
  obtain ⟨s,_,q,_,lt,r⟩ := tape.covers hlen
  have slot : At p d z t i (m.h.size a) s q := ⟨hlen,lt,r⟩
  obtain ⟨v,g,_⟩ := f _ _ _ _ slot
  exact ⟨_,Lookup.mk tape k slot g⟩

omit [View] in
theorem Filled.read (f : Filled L N p d z t Z c w)
    (h : Lookup p d z t Z c w a b) :
    body L N (Lookup p d z t Z c w) (Mark.marked lengthF p d) a b ∧
      m.O.le (m.h.size b) (m.O.mul c (m.h.size a)) := by
  obtain ⟨i,_,key,s,_,q,_,slot,gb⟩ := h
  obtain ⟨v,gv,⟨A,k,_,u⟩,le⟩ := f i (m.h.size a) s q slot
  cases Key.single key k
  cases gb.unique gv
  exact ⟨u,le⟩

def rate (W : List Nat) := (Node.layout W).cost (Recast.Names.layout W).rate

/-- A table is a collection of actual model elements and equations
for the bits of two tapes. The stored descriptions are literal words.
The name and formula inputs are read by the displayed graphs. -/
structure Data (p : m.R.Word) (d : Nat) (W : List Nat) where
  z : m.D
  t : m.D
  Z : m.D
  w : m.D
  nameCap : m.D
  block : m.D
  side : m.D
  names : Budget.Block m.h (m.O.len nameCap) block side
  nameBound : m.O.le (m.O.len (m.O.len p.code)) block
  sorted : Tape p d z t
  space : m.O.le (m.O.mul (m.R.emb (rate W)) (m.O.succ (cells p d))) (m.O.len Z)
  filled : Filled (Node.layout W) (Recast.Names.Graph W m nameCap block side)
    p d z t Z (m.R.emb (rate W)) w
  keyBound : m.O.le (m.O.len t) (m.O.mul (m.O.succ (cells p d)) (m.R.emb 5))
  descBound : m.O.le (m.O.len w)
    (m.O.mul (m.O.mul (m.R.emb (rate W)) (m.O.succ (cells p d))) (m.R.emb 5))

namespace Data
variable {W : List Nat} (u : Data p d W)

abbrev get := Lookup p d u.z u.t u.Z (m.R.emb (rate W)) u.w
abbrev name := Recast.Names.Graph W m u.nameCap u.block u.side

theorem total (h : Mark.retained lengthF p d a) : ∃ b, u.get a b :=
  u.filled.lookup u.sorted h

theorem single : Functional u.get := fun {_ _ _} => Lookup.single u.sorted

theorem equation (v : u.get a b) :
    body (Node.layout W) u.name u.get (Mark.marked lengthF p d) a b :=
  (u.filled.read v).1

theorem linear (v : u.get a b) :
    m.O.le (m.h.size b) (m.O.mul (m.R.emb (rate W)) (m.h.size a)) :=
  (u.filled.read v).2

theorem get_line (h : m.stream.member p a) : ∃ b, u.get a b :=
  u.total (Mark.line_retained _ _ h)

include u in
theorem polynomial :
    m.O.le u.w (FragModal.power m.R (m.R.addFn p.code (m.R.emb 2))
      (2*(5*(rate W*(copies d+16))))) := by
  apply Sharp.polynomial m.h
  apply m.h.discrete.trans u.descBound
  rw [m.h.discrete.mul_comm _ (m.R.emb 5),← m.R.mul_emb,← m.R.mul_emb,m.h.mul_eq,
    m.h.mul_eq,m.h.discrete.mul_assoc,m.h.discrete.mul_assoc]
  exact mul_l m.h _ (mul_l m.h _ (bound p d).1)
end Data
end
end SIT.Sharp.Recast.Build
