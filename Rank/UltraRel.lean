import Rank.UltraFilter
import SIT.SharpWorldLength
import SIT.FragNat

/-! A relational ultrapower of the standard arithmetic and transfer for all formulas. -/

namespace Rank.Ultra
open SIT SIT.Semantics
noncomputable section

private def equivalent : Setoid (ℕ → ℕ) where
  r f g := Often (fun i => f i = g i)
  iseqv := ⟨fun _ => Often.all fun _ => rfl,
    fun h => Often.mono h fun _ e => e.symm,
    fun h g => Often.mono (Often.inter h g) fun _ e => e.1.trans e.2⟩

def D := Quotient equivalent
def el (f : ℕ → ℕ) : D := Quotient.mk equivalent f
def rep (x : D) : ℕ → ℕ := Quotient.out (s := equivalent) x

theorem el_rep (x : D) : el (rep x) = x := Quotient.out_eq (s := equivalent) x
theorem el_eq {f g : ℕ → ℕ} : el f = el g ↔ Often (fun i => f i = g i) :=
  ⟨fun h => Quotient.exact (s := equivalent) h,fun h => Quotient.sound (s := equivalent) h⟩
theorem rep_el (f : ℕ → ℕ) : Often (fun i => rep (el f) i = f i) := el_eq.mp (el_rep _)

private abbrev N := FragBuss.standard.graphs

def M : Str D where
  zero x := Often fun i => N.zero (rep x i)
  succ x y := Often fun i => N.succ (rep x i) (rep y i)
  add x y z := Often fun i => N.add (rep x i) (rep y i) (rep z i)
  mul x y z := Often fun i => N.mul (rep x i) (rep y i) (rep z i)
  le x y := Often fun i => N.le (rep x i) (rep y i)

theorem one (a : ℕ → Prop) (f : ℕ → ℕ) :
    Often (fun i => a (rep (el f) i)) ↔ Often (fun i => a (f i)) :=
  Often.congr ((rep_el f).mono fun _ e => by rw [e])

theorem two (a : ℕ → ℕ → Prop) (f g : ℕ → ℕ) :
    Often (fun i => a (rep (el f) i) (rep (el g) i)) ↔ Often (fun i => a (f i) (g i)) :=
  Often.congr (((rep_el f).inter (rep_el g)).mono fun _ e => by rw [e.1,e.2])

theorem three (a : ℕ → ℕ → ℕ → Prop) (f g h : ℕ → ℕ) :
    Often (fun i => a (rep (el f) i) (rep (el g) i) (rep (el h) i)) ↔
      Often (fun i => a (f i) (g i) (h i)) :=
  Often.congr ((((rep_el f).inter (rep_el g)).inter (rep_el h)).mono fun _ e => by
    rw [e.1.1,e.1.2,e.2])

def lift (σ : ℕ → Val ℕ) : Val D := fun j => el (fun i => σ i j)

theorem lift_set (σ : ℕ → Val ℕ) (j : ℕ) (f : ℕ → ℕ) :
    set (lift σ) j (el f) = lift (fun i => set (σ i) j (f i)) := by
  funext k
  by_cases e : k = j <;> simp [lift,Semantics.set,e]

theorem forall_el {a : D → Prop} : (∀ x, a x) ↔ ∀ f, a (el f) :=
  ⟨fun h _ => h _,fun h x => (el_rep x) ▸ h (rep x)⟩

theorem los_rel (a : Fm) (σ : ℕ → Val ℕ) :
    M.sat (lift σ) a ↔ Often (fun i => FragBuss.standard.graphs.sat (σ i) a) := by
  induction a generalizing σ with
  | hole p _ => exact nomatch p
  | atom a =>
    cases a with
    | eq j k => exact el_eq
    | zero j => exact one N.zero _
    | succ j k => exact two N.succ _ _
    | add j k l => exact three N.add _ _ _
    | mul j k l => exact three N.mul _ _ _
    | le j k => exact two N.le _ _
  | imp a b ha hb => simp only [Str.sat,ha,hb,Often.imp_iff]
  | neg a ha => simp only [Str.sat,ha,Often.not_iff]
  | iff a b ha hb =>
    simp only [Str.sat,ha,hb]
    refine ⟨fun g => ?_,Often.congr⟩
    exact ((Often.imp_iff.mpr g.mp).inter (Often.imp_iff.mpr g.mpr)).mono fun _ e => ⟨e.1,e.2⟩
  | all j a ha =>
    simp only [Str.sat]
    rw [forall_el,Often.all_iff]
    exact forall_congr' fun f => by rw [lift_set,ha]
  | bd j k a ha =>
    simp only [Str.sat]
    rw [forall_el,Often.all_iff]
    apply forall_congr'
    intro f
    rw [lift_set,ha,Often.imp_iff]
    exact imp_congr (two N.le f (fun i => set (σ i) j (f i) k)) Iff.rfl

theorem valid (a : Fm) (h : FragBuss.standard.graphs.Valid a) : M.Valid a := by
  intro σ
  have l : lift (fun i j => rep (σ j) i) = σ := funext (fun j => el_rep _)
  rw [← l,los_rel]
  exact Often.all (fun _ => h _)

private def theory : FragModal.Model Sharp.T0 :=
  letI : Nonempty D := ⟨el id⟩
  let z := Sharp.World.ofModels (FragBuss.standard_models 0)
  FragModal.Model.ofModels M (fun a h => valid _ (z.basic a h))
    (fun a h g e => valid _ (z.induction a h g e))

def world : Sharp.World :=
  let t := Sharp.World.expands theory
  ⟨D,t.choose,t.choose_spec.1,t.choose_spec.2.2⟩

theorem graphs : world.M = M := (Sharp.World.expands theory).choose_spec.2.1

end
end Rank.Ultra
