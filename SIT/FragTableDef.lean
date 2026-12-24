import SIT.FragTable
import SIT.FragPosLines
import SIT.FragDefWord

/-!
# First-level definability of marking and slot credits

A missing key always occurs inside the input. This makes the universal
test at the end of the credit recursion a sharp scan. The auxiliary
credit streams themselves need only positive existential definitions.
-/
namespace SIT.FragTable
open FragDef
noncomputable section

variable {m : Model} {T : Tree} {Γ : Ctx m.D}
  {p a b : WFn m.h Γ} {n v : Fn Γ}

def Inside (p a : m.R.Word) := ∃ u v, p = m.stream.cat (m.stream.cat u a) v

theorem Inside.trans {p a b : m.R.Word} (h : Inside p a) (g : Inside a b) : Inside p b := by
  obtain ⟨u,v,rfl⟩ := h
  obtain ⟨w,z,rfl⟩ := g
  exact ⟨m.stream.cat u w,m.stream.cat z v,by simp only [m.stream.assoc]⟩

theorem inside_member {p a : m.R.Word} (h : m.stream.member p a) : Inside p a := by
  obtain ⟨r,_,_,v,e⟩ := h
  exact ⟨r,m.stream.cat m.stream.sep v,e.trans (m.stream.assoc _ _ _)⟩

theorem Tree.reach_inside {p a : m.R.Word} {n : m.D} {s : Path}
    (h : T.reach m n s p a) : Inside p a := by
  induction s generalizing p with
  | nil =>
    exact ⟨m.stream.empty,m.stream.empty,by rw [m.stream.leftId,m.stream.rightId]; exact h⟩
  | cons i s ih =>
    obtain ⟨w,hw,g⟩ := h
    exact Inside.trans (T.inside hw) (ih g)

theorem Tree.marked_inside {p a : m.R.Word} {n : m.D} {d : Nat}
    (h : T.marked m n p d a) : Inside p a := by
  obtain ⟨_,_,r,w,hs,hw⟩ := h
  exact (inside_member ⟨r,hs⟩).trans (reach_inside hw)

theorem someInside (hp : WNum m.h Γ p) {P : Γ.X → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {u : WFn m.h Δ}, WNum m.h Δ u → Both m.O Δ (fun x => P (r x) (u x))) :
    Both m.O Γ (fun x => ∃ a, Inside (p x) a ∧ P x a) := by
  refine (hp.subword (Nat.le_refl _) (G := fun x _ u _ => P x u)
    (fun {_ _} e {_ _ _} _ hu _ => hf e hu)).congr ?_
  intro x
  constructor
  · rintro ⟨r,a,v,h,q⟩
    exact ⟨a,⟨r,v,h⟩,q⟩
  · rintro ⟨a,⟨r,v,h⟩,q⟩
    exact ⟨r,a,v,h,q⟩

def Tree.Defined (T : Tree) (m : Model) :=
  ∀ {Γ : Ctx m.D} {n : Fn Γ} {a b : WFn m.h Γ} (i : Bool),
    Num m.O Γ n → WNum m.h Γ a → WNum m.h Γ b →
    Both m.O Γ (fun x => T.child m (n x) i (a x) (b x))

namespace Tree.Defined

theorem reach (ht : T.Defined m) (hn : Num m.O Γ n) (ha : WNum m.h Γ a)
    (hb : WNum m.h Γ b) (s : Path) :
    Both m.O Γ (fun x => T.reach m (n x) s (a x) (b x)) := by
  induction s generalizing Γ with
  | nil => exact ha.eq hb
  | cons i s ih =>
    refine (someInside ha (P := fun x u =>
      T.child m (n x) i (a x) u ∧ T.reach m (n x) s u (b x)) ?_).congr ?_
    · intro Δ r e u hu
      exact (ht i (hn.lift e) (ha.lift e) hu).and (ih (hn.lift e) hu (hb.lift e))
    · intro x
      exact ⟨fun ⟨u,_,h⟩ => ⟨u,h⟩,fun ⟨u,h,g⟩ => ⟨u,T.inside h,h,g⟩⟩

theorem hits (ht : T.Defined m) (hn : Num m.O Γ n) (hp : WNum m.h Γ p)
    (hb : WNum m.h Γ b) (s : Path) :
    Both m.O Γ (fun x => T.hits m (n x) (p x) s (b x)) := by
  refine (someInside hp (P := fun x u =>
    m.stream.member (p x) u ∧ T.reach m (n x) s u (b x)) ?_).congr ?_
  · intro Δ r e u hu
    exact ((hp.lift e).member hu (Nat.le_refl _)).and (ht.reach (hn.lift e) hu (hb.lift e) s)
  · intro x
    constructor
    · rintro ⟨u,_,⟨r,h⟩,g⟩
      exact ⟨r,u,h,g⟩
    · rintro ⟨r,u,h,g⟩
      exact ⟨u,inside_member ⟨r,h⟩,⟨r,h⟩,g⟩

theorem marked (ht : T.Defined m) (hn : Num m.O Γ n) (hp : WNum m.h Γ p)
    (hb : WNum m.h Γ b) (d : Nat) :
    Both m.O Γ (fun x => T.marked m (n x) (p x) d (b x)) := by
  unfold Tree.marked
  induction paths d with
  | nil => exact (hp.eq hp).neg.congr (by simp)
  | cons s ss ih =>
    exact ((ht.hits hn hp hb s).or ih).congr (fun _ => by simp)

end Tree.Defined
end
end SIT.FragTable
