import SIT.SharpGuardDepth

/-!
# Sharp guard-aware marking on actual proof strings

Base marks are path selections in printed lines. A single enlargement
marks the connecting implication and every formula position of the
guard. Charging uses only original printed positions with a larger
fixed path budget, even when identical words propagate a mark.
-/
namespace SIT.Sharp.Mark
open FragDef Words Grammar Marking FragCheck.Pattern
open Syntax (Guard binder)
open FragTable (Path paths mem_paths)
noncomputable section
variable {m : World} {Γ : Ctx m.D} {L : Fm} {a b c p g x : m.R.Word}
    {s : Path} {i : Bool} {d : Nat}

def under (L : Fm) (g b : m.R.Word) :=
  ∃ s ∈ paths (guardHeight L + 6), pick s g b

def extra (L : Fm) (u b : m.R.Word) :=
  ∃ x g a, binder tallies L u x g a ∧
    (b = m.R.word [.imp] ⋄ g ⋄ a ∨ under L g b)

def marked (L : Fm) (p : m.R.Word) (d : Nat) (b : m.R.Word) :=
  base p d b ∨ ∃ u, base p d u ∧ extra L u b

theorem below (hg : Guard L x g) (h : pick s g b) : under L g b :=
  ⟨s,mem_paths.mpr ((guard_frame hg).2 h),h⟩

theorem closure (h : marked L p d (m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g ⋄ a))
    (hg : Guard L x g) (ha : tallies.form m a) :
    marked L p d (m.R.word [.imp] ⋄ g ⋄ a) ∧
      ∀ {s b}, pick s g b → marked L p d b := by
  have hf := Syntax.guard_form hg
  have entry : binder tallies L (m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g ⋄ a) x g a :=
    ⟨rfl,hg.1.1,hf,hg,ha⟩
  rcases h with h | ⟨u,hu,y,v,w,k,e' | ⟨s,_,hs⟩⟩
  · exact ⟨Or.inr ⟨_,h,x,g,a,entry,Or.inl rfl⟩,
      fun h' => Or.inr ⟨_,h,x,g,a,entry,Or.inr (below hg h')⟩⟩
  · have bad := (FragWord.Word.same_cut m.ind e' rfl).1
    exact False.elim ((by decide : Tok.all ≠ .imp) (List.cons.inj (m.R.word_inj bad)).1)
  · have imp := pick_child hs (all_child hg.1.1 (tallies.form_imp hf ha))
    have gu := pick_child imp (imp_child hf ha false)
    have gv := k.2.2.2.1
    exact ⟨Or.inr ⟨_,hu,y,v,w,k,Or.inr (below gv imp)⟩,
      fun h' => Or.inr ⟨_,hu,y,v,w,k,Or.inr (below gv (pick_append gu h'))⟩⟩

theorem subset (h : marked L p d b) : base p (d + guardHeight L + 8) b := by
  rcases h with h|⟨_,hu,x,g,a,⟨rfl,hx,hf,_,ha⟩,hb⟩
  · exact base_more h (by omega)
  have im := base_child hu (all_child hx (tallies.form_imp hf ha))
  rcases hb with rfl|⟨s,hs,he⟩
  · exact base_more im (by omega)
  have g' := base_child im (imp_child hf ha false)
  exact base_more (base_pick g' he) (by have := mem_paths.mp hs; omega)

theorem child_subset (h : marked L p d a) (he : child i a b) :
    base p (d + guardHeight L + 9) b :=
  base_child (subset h) he

def retained (L : Fm) (p : m.R.Word) (d : Nat) (b : m.R.Word) :=
  marked L p d b ∨ ∃ a, marked L p d a ∧ ∃ i, child i a b

theorem retained_subset (h : retained L p d b) :
    base p (d + guardHeight L + 9) b := by
  rcases h with h|⟨_,ha,_,k⟩
  · exact base_more (subset h) (Nat.le_succ _)
  · exact child_subset ha k

theorem line_retained (L : Fm) (d : Nat) (h : m.stream.member p b) :
    retained L p d b := .inl (.inl (root d h))

theorem retained_inside (h : retained L p d b) : Occurs m.stream b p :=
  base_inside (retained_subset h)

theorem extra_def (L : Fm) {u b : WFn m.h Γ} (hu : Counted m Γ u) (hb : WordDef m Γ b) :
    Pred m.O Γ (fun y => extra L (u y) (b y)) := by
  refine (hu.binder_def L (P := fun y x g =>
    u y = m.R.word [.all] ⋄ x ⋄ b y ∨ under L g (b y)) ?_).congr ?_
  · intro Δ r e x g hx hg
    apply ((hu.toWordDef.lift e).eq
      ((WordDef.word m Δ [.all]).cat (hx.toWordDef.cat (hb.lift e)))).or
    unfold under
    apply choices (m := m)
    exact fun s => pick_def s hg (hb.lift e)
  intro y
  refine exists_congr fun x => exists_congr fun g => exists_congr fun a =>
    and_congr_right fun h => or_congr ?_ Iff.rfl
  simp only [h.1]
  exact ⟨fun k => (m.stream.leftCancel (m.stream.leftCancel k)).symm,fun k => by rw [k]⟩

theorem marked_def (L : Fm) (d : Nat) {p b : WFn m.h Γ}
    (hp : Counted m Γ p) (hb : WordDef m Γ b) :
    Pred m.O Γ (fun y => marked L (p y) d (b y)) := by
  apply (base_def d hp hb).or
  refine (hp.factor (P := fun y u => base (p y) d u ∧ extra L u (b y)) ?_).congr ?_
  · intro Δ r e u hu
    exact (base_def d (hp.lift e) hu.toWordDef).and (extra_def L hu (hb.lift e))
  intro y
  exact ⟨fun ⟨u,_,k⟩ => ⟨u,k⟩,fun ⟨u,h,k⟩ => ⟨u,base_inside h,h,k⟩⟩

theorem retained_def (L : Fm) (d : Nat) {p b : WFn m.h Γ}
    (hp : Counted m Γ p) (hb : WordDef m Γ b) :
    Pred m.O Γ (fun y => retained L (p y) d (b y)) := by
  apply (marked_def L d hp hb).or
  refine (hp.factor (P := fun y a =>
    marked L (p y) d a ∧ ∃ i, child i a (b y)) ?_).congr ?_
  · intro Δ r e a ha
    apply (marked_def L d (hp.lift e) ha.toWordDef).and
    refine ((pick_def [false] ha (hb.lift e)).or (pick_def [true] ha (hb.lift e))).congr ?_
    intro y
    simp [pick,Bool.exists_bool]
  intro y
  exact ⟨fun ⟨u,_,k⟩ => ⟨u,k⟩,fun ⟨u,h,k⟩ => ⟨u,base_inside (subset h),h,k⟩⟩

end
end SIT.Sharp.Mark
