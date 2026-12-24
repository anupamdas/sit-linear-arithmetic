import Bridge.View

/-!
# Relativizing the free slots of graphs and proof tests

A test applied to a variable formula word must also check that this
slot lies in the interpretation. For standard sentences the second
membership test is redundant.
-/
namespace SIT.Sharp.Recast
open Semantics Form Words FragModal
open Blocks.Cut
noncomputable section

namespace Outside
variable (m : Outside)

abbrev U := inner m.h m.poly
abbrev next := sub m.h m.poly
def down : Outside :=
  ⟨m.next,(Blocks.models_iff m.next.h m.next.hl).mp (Blocks.T_models_S (inner_models m.h m.poly 0))⟩
def zeroWorld : World :=
  ⟨m.next.D,m.next.O,inner_models m.h m.poly 0,m.next.hl⟩

def guard : List Nat → Fm → Fm
  | [], a => rel a
  | i::l, a => conj (member i) (guard l a)

theorem guard_wf (l : List Nat) (a : Fm) (w : a.WF) :
    (guard l a).WF := by
  induction l with
  | nil => exact rel_wf a w
  | cons i l h => exact ⟨member_wf i,h⟩

theorem guard_fresh (l : List Nat) (a : Fm) (i : Nat) (h : i ∉ l) (b : a.Fresh i) :
    (guard l a).Fresh i := by
  induction l with
  | nil => exact rel_fresh _ b
  | cons j l e =>
    simp only [List.mem_cons,not_or] at h
    exact ⟨member_fresh h.1,e h.2⟩

theorem guard_iff (l : List Nat) (a : Fm) (σ : Val m.D) :
    m.M.sat σ (guard l a) ↔ (∀ i ∈ l, m.U.mem (σ i)) ∧ m.M.sat σ (rel a) := by
  induction l with
  | nil => simp [guard]
  | cons i l e =>
    rw [guard,Str.sat_conj,member_iff m.h m.poly m.hl,e,List.forall_mem_cons,and_assoc]

theorem guard_sat (l : List Nat) (a : Fm) (hw : a.WF)
    (fr : ∀ j, j ∉ l → a.Fresh j) (σ : Val m.D) :
    m.M.sat σ (guard l a) ↔
      ∃ τ : Val m.down.D, (∀ i ∈ l, (τ i : m.U.El).val = σ i) ∧ m.down.M.sat τ a := by
  have ev (τ : Val m.down.D) (e : ∀ i ∈ l, (τ i : m.U.El).val = σ i) :
      m.M.sat σ (rel a) ↔ m.down.M.sat τ a := by
    refine Iff.trans ?_ (rel_sat m.h m.poly m.hl a hw τ)
    apply m.M.sat_free
    intro i hi
    exact (e i (Classical.byContradiction fun f => hi (rel_fresh _ (fr _ f)))).symm
  rw [guard_iff]
  constructor
  · rintro ⟨e,b⟩
    let τ : Val m.down.D := fun i => if h : i ∈ l then ⟨σ i,e i h⟩ else m.down.O.zero
    have s : ∀ i ∈ l, (τ i : m.U.El).val = σ i := by
      intro i h; simp only [τ,dif_pos h]
    exact ⟨_,s,(ev _ s).mp b⟩
  · rintro ⟨τ,e,b⟩
    refine ⟨fun i h => ?_,(ev τ e).mpr b⟩
    rw [← e i h]
    exact (τ i : m.U.El).property

def shift (t : SIT.Graph.Test) : SIT.Graph.Test where
  check := conj (member 2) (jtest t).check
  wf := ⟨member_wf 2,(jtest t).wf⟩
  fresh i u v := ⟨member_fresh u,(jtest t).fresh i u v⟩

theorem test (t : SIT.Graph.Test) (x y : m.D) :
    TestAt (shift t) m.M x y ↔
      ∃ p a : m.down.D, (p : m.U.El).val = x ∧ (a : m.U.El).val = y ∧ TestAt t m.down.M p a := by
  let σ : Val m.D := fun i => if i=3 then x else y
  have s : TestAt (shift t) m.M x y ↔ m.U.mem y ∧ TestAt (jtest t) m.M x y := by
    have h := (sat_test (shift t) m.M σ).symm
    rw [show (shift t).check = conj (member 2) (jtest t).check from rfl,
      Str.sat_conj,member_iff m.h m.poly m.hl,sat_test] at h
    exact h
  rw [s]
  constructor
  · rintro ⟨e,b⟩
    obtain ⟨g,h⟩ := (jcheck m.h m.poly m.hl t x ⟨y,e⟩).mp b
    exact ⟨_,_,rfl,rfl,h⟩
  · rintro ⟨p,a,rfl,rfl,h⟩
    exact ⟨a.property,(jcheck m.h m.poly m.hl t _ a).mpr ⟨p.property,h⟩⟩

theorem boxed (t : SIT.Graph.Test) (a : Fm) (σ : Val m.D) (τ : Val m.down.D) :
    m.M.sat σ (Blocks.B (shift t) a) ↔ m.down.M.sat τ (Blocks.B t a) := by
  rw [sat_box m.std,sat_box m.down.std]
  unfold HasProof Certified
  rw [← Blocks.Ground.coe m.std m.U m.down.std]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨q,c,_,e,b⟩ := (m.test ..).mp h
    have eq : c = m.down.std.emb (code a) := Subtype.ext e
    exact ⟨q,eq ▸ b⟩
  · rintro ⟨q,h⟩
    exact ⟨_,(m.test ..).mpr ⟨_,_,rfl,rfl,h⟩⟩

end Outside
end
end SIT.Sharp.Recast

