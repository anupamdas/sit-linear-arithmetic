import SIT.WordReplay

/-!
# Reusing previously emitted lines in an internal proof block

The premise of a fixed implication may be in the certificate prefix,
or it may have a local construction with a separate size estimate.
The output proof always uses ordinary source rules.
-/
namespace SIT.WordReplay
open Semantics RingOps Scan
open Param (Model)
variable {m : Model} {L : Lines.Labels m.R.Word}
    {q a u v y z : m.R.Word} {C D E : Nat}

theorem growth_chain (h : m.M.le u.scale (growth C q a))
    (g : m.M.le v.scale (growth D u a)) :
    m.M.le v.scale (growth (C+D) q a) := by
  unfold growth at *
  rw [Scan.power_add,← m.R.mul_assoc]
  exact m.R.trans g (m.R.mul_le_mul_right _ h)

theorem Emits.raise (h : Emits L C q a y) (le : C ≤ D) : Emits L D q a y := by
  obtain ⟨u,e,g,k,c⟩ := h
  have hle := power_le_power (a ⋄ (m.R.stream m.ind).sep) le
  exact ⟨u,e,g,k,m.R.trans c (m.R.mul_le_mul_left _ hle)⟩

theorem Emits.old (h : Good L q) (e : (m.R.stream m.ind).member q y) (C : Nat) (a : m.R.Word) :
    Emits L C q a y := ⟨q,Pref.refl _,h,e,growth_ge C q a⟩

theorem Emits.proof (hq : Good L q) (h : (m.R.stream m.ind).accept L u y)
    (le : m.M.le u.scale (power m (ModelMark.weight m a) C)) :
    Emits L C q a y := by
  let S := m.R.stream m.ind
  exact ⟨q ⋄ u,(Pref.refl q).extend u,S.good_cat (S.ok_mono L) hq h.1,
    S.member_right hq.1 (S.accept_member L h),m.R.mul_le_mul_left _ le⟩

def Available (L : Lines.Labels m.R.Word) (D : Nat) (q a y : m.R.Word) :=
  ∀ v, Pref q v → Good L v → Emits L D v a y

theorem Available.earlier (h : (m.R.stream m.ind).member q y) (D : Nat) (a : m.R.Word) :
    Available L D q a y := fun _ e g => Emits.old g (pref_member e h) _ _

theorem Available.proof (h : (m.R.stream m.ind).accept L u y)
    (le : m.M.le u.scale (power m (ModelMark.weight m a) D)) :
    Available L D q a y := fun _ _ g => Emits.proof g h le

theorem Available.extend (h : Available L D q a y) (e : Pref q u) : Available L D u a y :=
  fun _ j => h _ (trans e j)

theorem Emits.apply (hi : Emits L C q a (arrow L y z)) (hy : Available L D q a y)
    (hf : L.form z) (hc : (m.R.stream m.ind).clean z)
    (hz : m.M.le (ModelMark.weight m z) (power m (ModelMark.weight m a) E)) :
    Emits L (C+D+E) q a z := by
  let S := m.R.stream m.ind
  obtain ⟨u,eu,gu,mu,bu⟩ := hi
  obtain ⟨v,ev,gv,mv,bv⟩ := hy u eu gu
  have h := S.accept_snoc L gv hc ⟨hf,Or.inr (Or.inl ⟨y,mv,pref_member ev mu⟩)⟩
  refine ⟨_,trans (trans eu ev) (push_pref _ _),h.1,S.accept_member L h,?_⟩
  refine growth_chain (growth_chain bu bv) ?_
  change m.M.le (S.push v z).scale _
  rw [push_scale]
  exact m.R.mul_le_mul_left _ hz

end SIT.WordReplay
