import SIT.SharpBands

/-!
# Verification of a grid inside a larger proof

The invariant witnesses a prefix by a single cut of the fixed,
counted output. Its rank is compared at absolute event positions.
An empty terminal slot then takes up any unused capacity.
-/
namespace SIT.Sharp.Padded
open FragDef Semantics
variable {m : World} {Γ : Ctx m.D} {σ : Val m.D} {x : Γ.X}
  {a b n w N : m.D} {C tok : m.D → m.D → Prop} {keep : m.D → Prop}
  {p v out : m.R.Word} {T A : m.D → m.R.Word → Prop}

def Copies (m : World) (N : m.D) (keep : m.D → Prop) (tok : m.D → m.D → Prop) (L : Script m) :=
  ∀ {i j v}, L i j v → Slot m N keep tok i j v

theorem Copies.left {L R : Script m} (h : Copies m N keep tok (union L R)) :
    Copies m N keep tok L := fun {_ _ _} x => h (.inl x)

theorem Copies.right {L R : Script m} (h : Copies m N keep tok (union L R)) :
    Copies m N keep tok R := fun {_ _ _} x => h (.inr x)

theorem Copies.one (h : Copies m N keep tok (one m a b v)) : Slot m N keep tok a b v :=
  h ⟨rfl,rfl,rfl⟩

private def Progress (m : World) (a n w : m.D) (C : m.D → m.D → Prop)
    (out : m.R.Word) (A : m.D → m.R.Word → Prop) (s : m.D) :=
  m.O.le s n → ∃ v t, out = v ⋄ t ∧ C (m.O.add a (m.O.mul s w)) (m.h.size v) ∧ A s v

private theorem progress_def (hout : Counted m Γ (fun _ => out))
    (hc : RuleDef m.O Γ (fun _ => C)) (ha : Num m.O Γ (fun _ => a))
    (hn : Num m.O Γ (fun _ => n)) (hw : Num m.O Γ (fun _ => w))
    (inv : GridTape.Invariant m Γ A) :
    Pred m.O Γ.push (fun y => Progress m a n w C out A y.2) := by
  have hs := Num.last m.O Γ
  unfold Progress
  apply (hs.leS (hn.lift Γ.ext)).imp
  apply (hout.lift Γ.ext).cut (F := fun (y : Γ.push.X) v _ =>
    C (m.O.add a (m.O.mul y.2 w)) (m.h.size v) ∧ A y.2 v)
  intro Δ r e v t hv _
  have u := Γ.ext.comp e
  exact (hc u ((ha.lift u).add ((hs.lift e).mul (hw.lift u))) hv.toWordDef.size).and
    (inv u (hs.lift e) hv)

theorem group_run (hx : Γ.sat σ x) (hout : Counted m Γ (fun _ => out))
    (hc : RuleDef m.O Γ (fun _ => C)) (ha : Num m.O Γ (fun _ => a))
    (hn : Num m.O Γ (fun _ => n)) (hw : Num m.O Γ (fun _ => w))
    (inv : GridTape.Invariant m Γ A) (plan : GridTape.Plan m n w T)
    (comp : Compacted m N keep tok C out)
    (copy : Copies m N keep tok (group m a b n w T))
    (pref : Pref p out) (st : C a (m.h.size p)) (start : A m.O.zero p)
    (step : ∀ s q v, m.R.LT s n → T s v → A s q → A (m.O.succ s) (q ⋄ v)) :
    ∃ v, Pref v out ∧ C b (m.h.size v) ∧ Pref p v ∧ A n v := by
  have defn := progress_def hout hc ha hn hw inv
  have first : Progress m a n w C out A m.O.zero := by
    intro _
    obtain ⟨t,eq⟩ := pref
    refine ⟨p,t,eq,?_,start⟩
    rwa [m.h.discrete.mul_comm,m.h.discrete.mul_zero,m.h.discrete.add_zero]
  have next (s) (ih : Progress m a n w C out A s) :
      Progress m a n w C out A (m.O.succ s) := by
    intro le
    have lt : m.R.LT s n := succ_not_le m.h le
    obtain ⟨q,t,eq,c,h⟩ := ih (m.R.le_of_lt lt)
    obtain ⟨v,hv⟩ := plan.total s lt
    have slot : Slot m N keep tok (m.O.add a (m.O.mul s w))
        (m.O.add a (m.O.mul (m.O.succ s) w)) v := copy (Or.inl ⟨s,lt,hv,rfl,rfl⟩)
    obtain ⟨⟨u,e⟩,advance⟩ := slot.advance comp (u := q) ⟨t,eq⟩ c
    exact ⟨_,u,e,advance,step s q v lt hv h⟩
  have all := induct m.h (F := fun _ => Progress m a n w C out A) hx defn first next
  obtain ⟨v,t,eq,c,h⟩ := all n (m.h.discrete.refl _)
  have tail : Slot m N keep tok (m.O.add a (m.O.mul n w)) b m.stream.empty :=
    copy (Or.inr ⟨rfl,rfl,rfl⟩)
  have mid := m.R.trans (le_add m.h ..) tail.1
  have rank := comp.rank.mono (le_add m.h ..) (m.R.trans mid tail.2.1) st c
  refine ⟨v,⟨t,eq⟩,tail.gap comp c,?_,h⟩
  rw [eq] at pref
  exact pref.restrict ((size_le ..).mp rank)

end SIT.Sharp.Padded
