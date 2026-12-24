import SIT.FragCountAdd
import SIT.FragScanInd

/-!
# Counting occurrences of any two-sided letter predicate

A position j can be inspected by a sharp scan for the cut of length j.
The additive law is a consequence of the pair of position translations
for concatenation, including at the join between two nonstandard words.
-/
namespace SIT.FragCount
open FragDef Semantics FragBuss
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i}
  {F : D → (D → Prop) → D → D} {Γ : Ctx D}
  {w : WFn H Γ} {T : H.ring.Word → Prop}

def WTest (H : R.Models i) (T : H.ring.Word → Prop) :=
  ∀ {Δ : Ctx D} {u : WFn H Δ}, WNum H Δ u → Both R Δ (fun y => T (u y))

theorem WTest.positions (ht : WTest H T) (hi : 1 ≤ i) (hw : WNum H Γ w) :
    Test R Γ (fun x => H.letterAt hi T (w x)) := by
  intro Δ r e v hv
  exact (hw.lift e).letterAt hv hi (T := T) (fun {_ _} _ {_} hu => ht hu)

noncomputable def wc (H : R.Models i) (F : D → (D → Prop) → D → D)
    (hi : 1 ≤ i) (T : H.ring.Word → Prop) (w : H.ring.Word) : D :=
  F w.code (H.letterAt hi T w) (H.size w)

namespace Valid
variable (hf : Valid H F) (hi : 1 ≤ i)
include hf

theorem wc_graph (ht : WTest H T) {d : Fn Γ} (hw : WNum H Γ w) (hd : Num R Γ d) :
    Both R Γ (fun x => wc H F hi T (w x) = d x) :=
  hf.graph hw.code hw.size hd (ht.positions hi hw)

theorem wc_read (ht : WTest H T) (hw : WNum H Γ w)
    {A : Γ.X → D → Prop}
    (ha : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Both R Δ (fun x => A (r x) (v x))) :
    Both R Γ (fun x => A x (wc H F hi T (w x))) :=
  hf.observe hw.code hw.size (ht.positions hi hw) ha

theorem wc_le (T : H.ring.Word → Prop) (a : H.ring.Word) :
    R.le (wc H F hi T a) (H.size a) := hf.value_bound ..

theorem wc_zero (T : H.ring.Word → Prop) :
    wc H F hi T (RingOps.Word.empty H.ring) = H.ring.emb 0 := by
  unfold wc
  rw [H.size_nil,H.emb_zero,hf.value_zero]

open Classical in
theorem wc_single (ht : WTest H T) {a : H.ring.Word} (ha : a.scale = H.ring.emb 16) :
    wc H F hi T a = if T a then H.ring.emb 1 else H.ring.emb 0 := by
  apply Ctx.withWord (H := H) (Ctx.start R) a
  intro Δ _ _ τ y hy hw
  have one : H.size a = R.succ R.zero := by
    rw [H.size_one hi ha,H.emb_one,H.discrete.succ_zero]
  have lt : H.ring.LT R.zero (R.len a.code) := by
    apply H.ring.lt_of_lt_of_le _ (H.size_bound hi a)
    rw [H.size_one hi ha,← H.emb_zero]
    exact H.ring.one_pos
  have h := hf.value_step (P := fun _ => H.letterAt hi T a) hy (ht.positions hi hw) lt
  unfold wc
  rw [one,h,hf.value_zero]
  simp [H.at_single hi _ _ ha,H.discrete.succ_zero]

theorem wc_cat (ht : WTest H T) (a b : H.ring.Word) :
    wc H F hi T (FragWord.Word.cat (H.ind.weak hi) a b) =
      H.ring.addFn (wc H F hi T a) (wc H F hi T b) := by
  apply Ctx.withWord (H := H) (Ctx.start R) a
  intro Δ _ _ τ y hy ha
  apply Ctx.withWord (H := H) hy b
  intro Θ r e σ z hz hb
  have ha' := ha.lift e
  have hc := ha'.cat hb hi
  let c := FragWord.Word.cat (H.ind.weak hi) a b
  have l : R.le (H.ring.addFn (H.size a) (H.size b)) (R.len c.code) := by
    rw [← H.size_cat hi]
    exact H.size_bound hi c
  have left : F c.code (H.letterAt hi T c) (H.size a) = wc H F hi T a := by
    refine hf.value_agree (P := fun _ => H.letterAt hi T c) (Q := fun _ => H.letterAt hi T a) hi hz (ht.positions hi hc) (ht.positions hi ha') hc.code ha'.code
      ha'.size (H.ring.trans (H.ring.le_add_right _ _) l) (H.size_bound hi a) ?_
    intro j lt
    change H.letterAt hi T c j ↔ H.letterAt hi T a j
    rw [show c = (FragWord.stream H.ring (H.ind.weak hi)).cat a b from rfl,H.at_cat hi]
    exact ⟨fun h => h.resolve_right (fun ⟨k,he,_⟩ => lt (he ▸ H.ring.le_add_right _ k)),Or.inl⟩
  have right : F c.code (H.letterAt hi T c) (H.ring.addFn (H.size a) (H.size b)) =
      H.ring.addFn (F c.code (H.letterAt hi T c) (H.size a)) (wc H F hi T b) := by
    refine hf.value_add (P := fun _ => H.letterAt hi T c) (Q := fun _ => H.letterAt hi T b) hi hz (ht.positions hi hc) (ht.positions hi hb) hc.code hb.code
      ha'.size hb.size l (H.size_bound hi b) ?_
    intro j _
    change H.letterAt hi T c (H.ring.addFn (H.size a) j) ↔ H.letterAt hi T b j
    rw [show c = (FragWord.stream H.ring (H.ind.weak hi)).cat a b from rfl,H.at_cat hi]
    constructor
    · rintro (h|⟨k,he,g⟩)
      · exact (H.at_lt hi h (H.ring.le_add_right _ _)).elim
      · exact (H.ring.add_left_cancel he).symm ▸ g
    · exact fun g => Or.inr ⟨_,rfl,g⟩
  rw [left] at right
  change F c.code (H.letterAt hi T c) (H.size ((FragWord.stream H.ring (H.ind.weak hi)).cat a b)) = _
  rw [H.size_cat hi]
  exact right

end Valid
end SIT.FragCount
