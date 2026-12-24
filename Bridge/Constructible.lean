import Bridge.Label
import Bridge.Lookup
import Bridge.Pieces
import SIT.SharpSyntax

/-! # The guarded row operation satisfies the second-tape extension condition -/
namespace SIT.Sharp.Recast.Build
open Grammar FragLengthGraph Slots
open FragNode (Layout)
noncomputable section
variable {m : World} {p a : m.R.Word} {L : Layout} {N : Map m}
  {d C : Nat} {z t Z c i : m.D}

def Good (p : m.R.Word) := m.stream.good (m.stream.ok (Recast.labels m)) p

theorem form (h : Good p) (key : slots p d i a) : tallies.form m a := by
  obtain ⟨_,_,r,b,seg,sel⟩ := (represented (d := order d) (q := p) (b := a)).mp ⟨_,key⟩
  exact Mark.pick_form (h.2 r b seg).1 sel

theorem names_mono (hN : Names N C p) (key : slots p d i a) : Names N C a := by
  have hh := Mark.base_inside ((represented (d := order d) (q := p) (b := a)).mp ⟨_,key⟩)
  exact fun u hu le => hN u hu (m.R.trans le (size_le_of_occurs hh))

theorem constructible (L : Layout) (Z : m.D) (tape : Tape p d z t) (g : Good p)
    (func : Functional N) (hN : Names N C p) :
    let c := m.R.emb (L.cost C)
    Queue.Constructible m z (m.R.emb 16) (cells p d) (lengths m (slots p d))
      (letters m (slots p d)) (scan m (cells p d) t z)
      Z (m.R.emb 16) c (make L N p d z t Z c) (ok L N p d z t Z c) := by
  intro c w i a s q slot ih
  obtain ⟨B,key,rfl⟩ := slot.1
  let T := Lookup p d z t Z c w
  let M := Mark.marked lengthF p d
  have ready (act : M B) (j b) (child : Mark.child j B b) : Ready T (L.cost C) b := by
    obtain ⟨k,hk⟩ := retained (show Mark.retained lengthF p d b from Or.inr ⟨B,act,j,child⟩)
    obtain ⟨E,r,l⟩ := Lookup.exists tape slot ih hk (fun bad =>
      Mark.child_shorter child ((size_le ..).mp bad))
    refine ⟨Mark.child_form child,E,r,?_⟩
    unfold Bounded
    rw [m.h.mul_eq]
    exact l
  obtain ⟨E,body,bd⟩ := build (T:=T) (L:=L) M (names_mono hN key) (form g key) ready
  unfold Bounded at bd
  rw [m.h.mul_eq] at bd
  have made : make L N p d z t Z c i (m.h.size B) w E := ⟨_,key,rfl,body⟩
  refine ⟨E,made,⟨made,bd⟩,m.h.discrete.trans bd (mul_l m.h _ (le_add m.h _ _)),?_⟩
  rintro v ⟨b,hb,_,v'⟩
  cases Key.single key hb
  exact body_unique (N:=N) (L:=L) (T:=T) M func (fun {_ _ _} => Lookup.single tape) v' body

end
end SIT.Sharp.Recast.Build
