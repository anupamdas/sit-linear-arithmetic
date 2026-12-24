import SIT.FragModalReplayStep

/-!
# Reusing previously emitted lines in an internal proof block

The premise of a fixed implication may be in the certificate prefix,
or it may have a local construction with a separate size estimate.
The output proof always uses ordinary source rules.
-/
namespace SIT.FragModal.Replay
open Semantics RingOps
variable {T : Theory} {m : Model T} {hp : T.Positive} {L : Lines.Labels m.R.Word}
    {q a u v y z : m.R.Word} {C D E : Nat}

theorem growth_chain (h : m.M.le u.scale (growth C q a))
    (g : m.M.le v.scale (growth D u a)) :
    m.M.le v.scale (growth (C+D) q a) := by
  unfold growth at *
  rw [power_add,← m.R.mul_assoc]
  exact m.R.trans g (m.R.mul_le_mul_right _ h)

local infixr:70 " ⋄ " => FragWord.Word.cat (m.weak hp)

theorem power_le_power (x : m.R.Word) (h : C ≤ D) :
    m.M.le (power m.R x.scale C) (power m.R x.scale D) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [power_add]
  exact m.R.le_mul_of_pos_right _ (power_pos x i)

theorem Emits.raise (h : Emits hp L C q a y) (le : C ≤ D) : Emits hp L D q a y := by
  obtain ⟨u,e,g,k,c⟩ := h
  have hle := power_le_power (a ⋄ (m.stream hp).sep) le
  exact ⟨u,e,g,k,m.R.trans c (m.R.mul_le_mul_left _ hle)⟩

theorem Emits.old (h : Good hp L q) (e : (m.stream hp).member q y) (C : Nat) (a : m.R.Word) :
    Emits hp L C q a y := ⟨q,Pref.refl _,h,e,growth_ge (pos := hp) C q a⟩

theorem Emits.proof (hq : Good hp L q) (h : (m.stream hp).accept L u y)
    (le : m.M.le u.scale (power m.R (weight m a) C)) :
    Emits hp L C q a y := by
  let S := m.stream hp
  exact ⟨q ⋄ u,(Pref.refl q).extend u,S.good_cat (S.ok_mono L) hq h.1,
    S.member_right hq.1 (S.accept_member L h),m.R.mul_le_mul_left _ le⟩

def Available (hp : T.Positive) (L : Lines.Labels m.R.Word) (D : Nat) (q a y : m.R.Word) :=
  ∀ v, Pref hp q v → Good hp L v → Emits hp L D v a y

theorem Available.earlier (h : (m.stream hp).member q y) (D : Nat) (a : m.R.Word) :
    Available hp L D q a y := fun _ e g => Emits.old g (Pref.member e h) _ _

theorem Available.proof (h : (m.stream hp).accept L u y)
    (le : m.M.le u.scale (power m.R (weight m a) D)) :
    Available hp L D q a y := fun _ _ g => Emits.proof g h le

theorem Available.extend (h : Available hp L D q a y) (e : Pref hp q u) : Available hp L D u a y :=
  fun _ j => h _ (e.trans j)

theorem Emits.apply (hi : Emits hp L C q a (arrow hp L y z)) (hy : Available hp L D q a y)
    (hf : L.form z) (hc : (m.stream hp).clean z)
    (hz : m.M.le (weight m z) (power m.R (weight m a) E)) :
    Emits hp L (C+D+E) q a z := by
  let S := m.stream hp
  obtain ⟨u,eu,gu,mu,bu⟩ := hi
  obtain ⟨v,ev,gv,mv,bv⟩ := hy u eu gu
  have h := S.accept_snoc L gv hc ⟨hf,Or.inr (Or.inl ⟨y,mv,Pref.member ev mu⟩)⟩
  refine ⟨_,(eu.trans ev).trans (push_pref _ _),h.1,S.accept_member L h,?_⟩
  refine growth_chain (growth_chain bu bv) ?_
  change m.M.le (S.push v z).scale _
  rw [push_scale]
  exact m.R.mul_le_mul_left _ hz

end SIT.FragModal.Replay
