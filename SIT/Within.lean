import SIT.Varying
import SIT.UniformSchema

/-!
# A common storage bound for all structural tests in a proof

A recognition routine only needs to work up to the scale of the
containing proof. The restrictions disappear on passing to proof codes.
-/

namespace SIT.UniformB
open Semantics.RingOps
open Param (Model Ctx Ext Proj Fun WFun Family)

def cap (m : Model) (L : Lines.Labels m.R.Word) (n : m.D) : Lines.Labels m.R.Word where
  form w := m.M.le w.scale n ∧ L.form w
  ax w := m.M.le w.scale n ∧ L.ax w
  name w := m.M.le w.scale n ∧ L.name w
  impTag := L.impTag
  allTag := L.allTag

section
variable (m : Model) (L : Lines.Labels m.R.Word) {n : m.D} {p r a : m.R.Word}

theorem ok_cap (ha : m.M.le a.scale n) :
    (m.R.stream m.ind).ok (cap m L n) r a ↔ (m.R.stream m.ind).ok L r a := by
  unfold Lines.Stream.ok cap
  simp only [and_iff_right ha]
  refine and_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_))
  apply exists_congr
  intro v
  apply exists_congr
  intro u
  refine ⟨fun ⟨⟨_,h⟩,hs⟩ => ⟨h,hs⟩,?_⟩
  rintro ⟨h,hu,he⟩
  rw [he] at ha
  have hv := m.R.trans (Word.left_le_cat_scale m.ind v u)
    (m.R.trans (Word.right_le_cat_scale m.ind L.allTag _) ha)
  exact ⟨⟨hv,h⟩,hu,he⟩

theorem good_cap (hp : m.M.le p.scale n) :
    let S := m.R.stream m.ind
    S.good (S.ok (cap m L n)) p ↔ S.good (S.ok L) p := by
  intro S
  refine and_congr Iff.rfl (forall_congr' fun r => forall_congr' fun a => ?_)
  exact imp_congr_right fun h => ok_cap m L (m.R.trans (Word.segment_bounds m.ind h).2 hp)

theorem accept_cap (hp : m.M.le p.scale n) :
    (m.R.stream m.ind).accept (cap m L n) p a ↔ (m.R.stream m.ind).accept L p a :=
  and_congr (good_cap m L hp) Iff.rfl

end

abbrev Within (Γ : Ctx) (L : Family) (n : Fun Γ) : Prop :=
  Varying Γ (fun m x => cap m (L m) (n m x))

variable {Γ : Ctx} {L : Family} {n a : Fun Γ}

/-- The common cap cancels because every queried word is a subword of
    the input. In particular the result is independent of that parameter. -/
theorem Within.acceptCodes (h : Within Γ L n) (hn : Num Γ n) (ha : Num Γ a) :
    Pred Γ (fun m x => ∃ w z : m.R.Word, w.code = n m x ∧ z.code = a m x ∧
      (m.R.stream m.ind).accept (L m) w z) := by
  apply (Varying.acceptCode h hn ha).congr
  intro m x
  exact exists_congr fun w => exists_congr fun _ => and_congr_right fun he =>
    and_congr Iff.rfl (accept_cap m (L m) (he ▸ w.scale_le_code))

end SIT.UniformB

namespace SIT.ModelSchema
open Param (Model Ctx Fun)
open UniformB

theorem Bounded.within {Γ : Ctx} {s : ∀ m, Syntax m} {n : Fun Γ}
    (h : Bounded Γ (fun m x => (s m).cap (n m x))) (hn : Num Γ n)
    (hi : WNum Γ (fun m _ => m.R.word [.imp]))
    (ha : WNum Γ (fun m _ => m.R.word [.all])) :
    Within Γ (fun m => (s m).labels) n where
  k := h.k
  impTag := hi
  allTag := ha
  form := h.form
  ax := fun {_ _} e {_} hw => h.axWithin hn e hw
  name := h.name

end SIT.ModelSchema
