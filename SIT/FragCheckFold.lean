import SIT.FragCheckMemoryUnique
import SIT.FragScanCuts
import SIT.FragPosFactor

/-!
# A two-state local computation over formula occurrences

For every suffix at most one formula starts there, by prefix freeness.
Its two bits are stored at the token length of that suffix. A consultation
of a child moves strictly to the right. This is an ordinary word scan,
with no assumption of standard syntax or a list of nodes.
-/
namespace SIT.FragCheck.Fold
open FragDef FragTable FragScan
noncomputable section
variable {m : Model}

abbrev W (m : Model) := m.R.Word
abbrev Values (m : Model) := Bool → W m → W m → Prop

def CanEval (m : Model) (Γ : Ctx m.D) (v : Γ.X → Values m) :=
  ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a u : WFn m.h Δ},
    WNum m.h Δ a → WNum m.h Δ u → ∀ b, Both m.O Δ (fun x => v (r x) b (a x) (u x))

structure Parser (m : Model) where
  form : W m → Prop
  test : Delta m.h form
  free : ∀ {a b u v : W m}, form a → form b → a ⋄ u = b ⋄ v → a = b

structure Engine {m : Model} (G : Parser m) where
  op : W m → Bool → Values m → Prop
  agree : ∀ {a : W m} {b : Bool} {u v : Values m},
    (∀ (c : Bool) (d r l : W m), G.form d → l ≠ m.stream.empty →
      a = l ⋄ d ⋄ r → (u c d r ↔ v c d r)) → (op a b u ↔ op a b v)
  test : ∀ {Γ : Ctx m.D} {a : WFn m.h Γ} {v : Γ.X → Values m},
    WNum m.h Γ a → CanEval m Γ v → ∀ b, Both m.O Γ (fun x => op (a x) b (v x))

variable {G : Parser m} (E : Engine G)
  {Γ : Ctx m.D} {w a u : WFn m.h Γ}
local notation "hi" => (Nat.le_refl 1)

def cap (w : W m) := m.O.succ (m.O.add w.code w.code)

theorem cap_num (hw : WNum m.h Γ w) : Num m.O Γ (fun x => cap (w x)) :=
  (hw.code.add hw.code).succ

theorem in_range (l a : W m) :
    m.R.LT (m.h.size a) (m.O.len (cap (l ⋄ a))) := by
  unfold cap
  rw [m.h.len_odd]
  have a' := (m.h.size_le hi a (l ⋄ a)).mpr (FragWord.Word.right_le_cat_scale m.ind l a)
  exact m.R.lt_of_le_of_lt (m.R.trans a' (m.h.size_bound hi _)) (m.h.discrete.succ_gt _)

theorem earlier {l : W m} (hl : l ≠ m.stream.empty) (a : W m) :
    m.R.LT (m.h.size a) (m.h.size (l ⋄ a)) := by
  intro bad
  have e := m.R.antisymm ((m.h.size_le hi _ _).mp bad)
    (FragWord.Word.right_le_cat_scale m.ind l a)
  have hs : m.R.mulFn l.scale a.scale = m.R.mulFn (m.R.emb 1) a.scale :=
    e.trans (m.R.one_mul _).symm
  exact hl ((Semantics.RingOps.Word.eq_empty _).mpr (m.R.mul_cancel a.scale_ne hs))

def step (w : W m) : Memory.Rule m := fun b j v =>
  ∃ l a r : W m, w = (l ⋄ a) ⋄ r ∧ G.form a ∧ m.h.size (a ⋄ r) = j ∧
    E.op a b (fun c d s => v c (m.h.size (d ⋄ s ⋄ r)))

theorem causal (w : W m) : Memory.Causal m (step E w) := by
  intro b j u v same
  unfold step
  refine exists_congr fun l => exists_congr fun a => exists_congr fun r =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => E.agree ?_
  intro c d s p _ ne eq
  apply same
  rw [← h,eq,assoc,assoc]
  exact earlier ne _

theorem canRead (hw : WNum m.h Γ w) : Memory.CanRead m Γ (fun x => step E (w x)) := by
  intro Δ r e j p n hj hp hn b
  apply (hw.lift e).subword hi (G := fun x _ a u =>
    G.form a ∧ m.h.size (a ⋄ u) = j x ∧
      E.op a b (fun c d s => Memory.read m (p x) (n x) c (m.h.size (d ⋄ s ⋄ u))))
  intro Θ s f l a u _ ha hu
  refine (G.test ha).and (((ha.cat hu hi).size.eq (hj.lift f)).and ?_)
  refine E.test ha (v := fun x c d v =>
    Memory.read m (p (s x)) (n (s x)) c (m.h.size (d ⋄ v ⋄ u x))) ?_ b
  intro Υ z g d v hd hv c
  have h := (hd.cat (hv.cat (hu.lift g) hi) hi).size
  cases c
  · exact (hn.lift (f.comp g)).bit h m.h hi
  · exact (hp.lift (f.comp g)).bit h m.h hi

theorem total (w : W m) : Memory.ExistsTrace m (cap w) (step E w) := by
  apply Ctx.withWord (H := m.h) (Memory.sat m) w
  intro Δ r e σ x hx hw
  exact Memory.total (F := fun _ => step E w) (t := fun _ => cap w) hx (canRead E hw) (cap_num hw) (causal E w)

def eval (w : W m) : Values m := fun b a u =>
  Memory.At m (cap w) (step E w) b (m.h.size (a ⋄ u))

theorem eval_def (hw : WNum m.h Γ w) (ha : WNum m.h Γ a) (hu : WNum m.h Γ u) (b : Bool) :
    Both m.O Γ (fun x => eval E (w x) b (a x) (u x)) :=
  Memory.at_def (canRead E hw) (cap_num hw) (ha.cat hu hi).size
    (fun _ => causal E _) (fun _ => total E _) b

theorem at_node {w a u l : W m} (h : w = l ⋄ a ⋄ u) (ha : G.form a) (b : Bool) :
    eval E w b a u ↔ E.op a b (fun c d s => eval E w c d (s ⋄ u)) := by
  unfold eval
  rw [Memory.equation (causal E _) (total E _) b (h.symm ▸ in_range l (a ⋄ u))]
  constructor
  · rintro ⟨p,d,r,e,hd,he,t⟩
    rw [assoc,h] at e
    have h₁ : m.R.mulFn l.scale (a ⋄ u).scale = m.R.mulFn p.scale (d ⋄ r).scale :=
      congrArg Semantics.RingOps.Word.scale e
    rw [(m.h.size_eq hi _ _).mp he] at h₁
    have h₂ := (FragWord.Word.same_cut m.ind e (m.R.mul_cancel (a ⋄ u).scale_ne h₁)).2
    obtain rfl := G.free ha hd h₂
    obtain rfl := m.stream.leftCancel h₂
    exact t
  · exact fun o => ⟨l,a,u,h.trans (assoc ..).symm,ha,rfl,o⟩

end
end SIT.FragCheck.Fold
