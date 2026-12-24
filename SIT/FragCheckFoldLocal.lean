import SIT.FragCheckFold

/-!
# Independence from the surrounding word

Two occurrences of the same literal formula have the same two bits. We
compare a table on a factor with its enclosing table by an internal
induction over positions of the factor. This gives a recursive equation
for one fixed test on literal words.
-/

namespace SIT.FragCheck.Fold
open FragDef FragTable FragScan
noncomputable section

variable {m : Model} {G : Parser m} (E : Engine G)
local notation "hi" => (Nat.le_refl 1)

def Agrees (w a v : W m) (j : m.D) :=
  ∀ l d r : W m, a = (l ⋄ d) ⋄ r → G.form d → m.h.size (d ⋄ r) = j →
    (eval E a true d r ↔ eval E w true d (r ⋄ v)) ∧
    (eval E a false d r ↔ eval E w false d (r ⋄ v))

theorem agree_def {Γ : Ctx m.D} {w a v : WFn m.h Γ} {j : Fn Γ}
    (hw : WNum m.h Γ w) (ha : WNum m.h Γ a) (hv : WNum m.h Γ v) (hj : Num m.O Γ j) :
    Both m.O Γ (fun x => Agrees E (w x) (a x) (v x) (j x)) := by
  let F (x : Γ.X) (_ d r : W m) := G.form d → m.h.size (d ⋄ r) = j x →
    (eval E (a x) true d r ↔ eval E (w x) true d (r ⋄ v x)) ∧
    (eval E (a x) false d r ↔ eval E (w x) false d (r ⋄ v x))
  have df {Δ : Ctx m.D} {z : Δ.X → Γ.X} (e : Ext Δ Γ z) {l d r : WFn m.h Δ}
      (_ : WNum m.h Δ l) (hd : WNum m.h Δ d) (hr : WNum m.h Δ r) :
      Both m.O Δ (fun y => F (z y) (l y) (d y) (r y)) := by
    have g (b : Bool) := (eval_def E (ha.lift e) hd hr b).iff
      (eval_def E (hw.lift e) hd (hr.cat (hv.lift e) hi) b)
    exact (G.test hd).imp (((hd.cat hr hi).size.eq (hj.lift e)).imp ((g true).and (g false)))
  refine ⟨ha.allSubword hi (G := F) (fun {_ _} e {_ _ _} p q r => (df e p q r).yes),?_⟩
  refine (ha.subword hi (G := fun x l d r => ¬ F x l d r)
    (fun {_ _} e {_ _ _} p q r => (df e p q r).neg)).yes.congr ?_
  intro x
  change (∃ l d r, a x = (l ⋄ d) ⋄ r ∧ ¬ F x l d r) ↔
    ¬∀ l d r, a x = (l ⋄ d) ⋄ r → F x l d r
  simp

theorem local_at {w a l v : W m} (h : w = l ⋄ a ⋄ v)
    (ha : G.form a) (b : Bool) :
    eval E a b a m.stream.empty ↔ eval E w b a v := by
  have z : ∀ j, m.R.LT j (m.O.len (cap a)) → Agrees E w a v j := by
    apply Ctx.withWord (H := m.h) (Memory.sat m) w
    intro Γ r e σ x hx hw
    apply Ctx.withWord (H := m.h) hx a
    intro Δ r' e' τ y hy hw'
    apply Ctx.withWord (H := m.h) hy v
    intro Θ r'' e'' υ t ht hv
    refine Memory.below ht (cap_num (hw'.lift e'')) ?_ ?_
    · intro Ξ s f k hk
      exact agree_def E (hw.lift (e'.comp (e''.comp f))) (hw'.lift (e''.comp f)) (hv.lift f) hk
    · intro j _ ih p d r eq hd size
      have e₁ := eq.trans (assoc ..)
      have e₂ : w = (l ⋄ p) ⋄ d ⋄ r ⋄ v := by
        rw [h,e₁]; simp only [assoc]
      have both (b : Bool) : eval E a b d r ↔ eval E w b d (r ⋄ v) := by
        rw [at_node E e₁ hd,at_node E e₂ hd]
        apply E.agree
        intro c u s q hu hq he
        have lt : m.R.LT (m.h.size (u ⋄ s ⋄ r)) j := by
          rw [← size,he,assoc,assoc]
          exact earlier hq _
        have z : a = ((p ⋄ q) ⋄ u) ⋄ s ⋄ r := by
          rw [e₁,he]; simp only [assoc]
        have g := ih _ lt _ _ _ z hu rfl
        rw [← assoc s]
        cases c
        · exact g.2
        · exact g.1
      exact ⟨both true,both false⟩
  have f := in_range m.stream.empty a
  rw [leftId] at f
  have d := z _ f m.stream.empty a m.stream.empty (by rw [leftId,rightId]) ha (by rw [rightId])
  rw [leftId] at d
  cases b
  · exact d.2
  · exact d.1

def root (b : Bool) (a : W m) := eval E a b a m.stream.empty

theorem root_def (b : Bool) : Delta m.h (root E b) := by
  intro Γ a ha
  exact eval_def E ha ha (WNum.empty m.h Γ) b

theorem root_eq {a : W m} (ha : G.form a) (b : Bool) :
    root E b a ↔ E.op a b (fun c d _ => root E c d) := by
  have h : a = m.stream.empty ⋄ a ⋄ m.stream.empty := by rw [leftId,rightId]
  rw [root,at_node E h ha]
  apply E.agree
  intro c d r p hd _ eq
  rw [rightId]
  exact (local_at E eq hd c).symm

end
end SIT.FragCheck.Fold
