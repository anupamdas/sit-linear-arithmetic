import SIT.SharpFirstTape
import Bridge.BuildLayout
import SIT.SharpBuild

/-! # Looking up earlier entries by their literal key words -/
namespace SIT.Sharp.Recast.Build
open FragDef FragLengthGraph Slots
open FragNode (Layout)
noncomputable section
variable {m : World}

abbrev At (p : m.R.Word) (d : Nat) (z t : m.D) :=
  Queue.Slot m.O z (m.R.emb 16) (cells p d) (lengths m (slots p d))
    (letters m (slots p d)) (scan m (cells p d) t z)

abbrev Here (p : m.R.Word) (d : Nat) (Z c w s a : m.D) :=
  CellWord m Z (m.R.emb 16) (m.O.mul c (m.O.succ (cells p d))) w
    (m.O.mul c s) (m.O.mul c (m.O.succ a))

def Lookup (p : m.R.Word) (d : Nat) (z t Z c w : m.D) (a b : m.R.Word) :=
  ∃ i, m.O.le i (m.O.len z) ∧ slots p d i a ∧
  ∃ s, m.O.le s (m.O.len z) ∧ ∃ q, m.O.le q (m.O.len z) ∧
    At p d z t i (m.h.size a) s q ∧ Here p d Z c w s (m.h.size a) b

def make (L : Layout) (N : Map m) (p : m.R.Word) (d : Nat) (z t Z c : m.D) : Queue.Builder m :=
  fun i a w v => ∃ B, slots p d i B ∧ m.h.size B = a ∧
    body L N (Lookup p d z t Z c w) (Mark.marked lengthF p d) B v

def ok (L : Layout) (N : Map m) (p : m.R.Word) (d : Nat) (z t Z c : m.D) : Queue.Builder m :=
  fun i a w v => make L N p d z t Z c i a w v ∧ m.O.le (m.h.size v) (m.O.mul c a)

abbrev Earlier (L : Layout) (N : Map m) (p : m.R.Word) (d : Nat) (z t Z c w s : m.D) :=
  Queue.Earlier m.O z (m.R.emb 16) (cells p d) (lengths m (slots p d))
    (letters m (slots p d)) (scan m (cells p d) t z)
    (Queue.Stored m Z (m.R.emb 16) (cells p d) c (ok L N p d z t Z c) w) s

variable {L : Layout} {N : Map m} {p B E E' : m.R.Word} {d : Nat} {z t Z c w v i a s q j : m.D}

theorem Lookup.mk (tape : Tape p d z t) (key : slots p d i B)
    (slot : At p d z t i (m.h.size B) s q) (cell : Here p d Z c w s (m.h.size B) E) :
    Lookup p d z t Z c w B E := by
  obtain ⟨bi,_,bs,bq⟩ := slot.bounds m.h tape
  exact ⟨_,bi,key,_,bs,_,bq,slot,cell⟩

theorem Lookup.single (tape : Tape p d z t)
    (f : Lookup p d z t Z c w B E) (g : Lookup p d z t Z c w B E') : E = E' := by
  obtain ⟨i,_,hi,s,_,q,_,a,x⟩ := f
  obtain ⟨j,_,hj,s',_,q',_,b,y⟩ := g
  have pin := pinned (Key := slots p d) (fun {_ _ _} => Key.single)
    tape hi hj a.2.1 b.2.1 a.2.2 b.2.2
  cases pin.1
  exact x.unique y

theorem Lookup.exists (tape : Tape p d z t) (slot : At p d z t i a s q)
    (ih : Earlier L N p d z t Z c w s)
    (key : slots p d j B) (lt : ¬m.O.le a (m.h.size B)) :
    ∃ E, Lookup p d z t Z c w B E ∧ m.O.le (m.h.size E) (m.O.mul c (m.h.size B)) := by
  obtain ⟨u,v,s',_,E,cell,h⟩ := Queue.Earlier.shorter m.h tape slot ih
    (show lengths m (slots p d) j (m.h.size B) from ⟨B,key,rfl⟩) lt
  exact ⟨_,Lookup.mk tape key s' cell,h.2⟩

theorem Lookup.transfer (tape : Tape p d z t) (slot : At p d z t i a s q)
    (same : ∀ k e, ¬m.O.le (m.O.mul c s) k →
      (Cell m.O Z (m.R.emb 16) (m.O.mul c (m.O.succ (cells p d))) w k e ↔
       Cell m.O Z (m.R.emb 16) (m.O.mul c (m.O.succ (cells p d))) v k e))
    (lt : ¬m.O.le a (m.h.size B)) (f : Lookup p d z t Z c w B E) :
    Lookup p d z t Z c v B E := by
  obtain ⟨j,_,hj,u,_,r,_,st,cell⟩ := f
  apply Lookup.mk tape hj st
  apply cell.transfer_prefix
  intro k e h
  apply same
  rw [st.length m.h] at h
  exact fun bad => h (m.h.discrete.trans (slot.before m.h tape st lt c) bad)

theorem literal (L : Layout) (N : Map m) (Z c : m.D) (tape : Tape p d z t) :
    Queue.BuildLiteral m z (lengths m (slots p d)) (letters m (slots p d))
      (make L N p d z t Z c) := by
  rintro i j a ⟨B,hi,rfl⟩ ⟨C,hj,h⟩ same w v
  have eq := (Slots.same_iff (Key := slots p d) (fun {_ _ _} => Key.single)
    tape.raw hi hj h.symm).mp same
  subst C
  constructor
  · rintro ⟨u,key,e,b⟩
    cases Key.single hi key
    exact ⟨B,hj,e,b⟩
  · rintro ⟨u,key,e,b⟩
    cases Key.single hj key
    exact ⟨B,hi,e,b⟩

end
end SIT.Sharp.Recast.Build
