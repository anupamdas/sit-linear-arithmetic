import Rank.Trim
import Rank.LedgerPass

/-!
# A bounded test for a failing line

The labelling is given by bounded predicates in the ambient model.
On short words read the original code. On the finitely many longer
spellings use a finite conjunction of tests against fixed parameters.
No definability assumption on the external replacement function is made.
-/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain
open Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {x y z a b c p w : T m} {t n s i j : m.X}
  {xs ys : List (T m)} {f : T m → T m} {L : MarksOn m} {ps fs : List Fm}

namespace ReplayScan

def splitHere (v : T m) :=
  v = nil m ∨ ∃ u : T m, size u ≤ size v ∧ v = u ⋄ tok m .sep

theorem split_iff : splitHere p ↔ (S0 m).breakAt p := by
  refine or_congr Iff.rfl ?_
  constructor
  · exact fun ⟨u,_,e⟩ => ⟨u,e⟩
  rintro ⟨u,h⟩
  change p = u ⋄ tok m .sep at h
  exact ⟨u,by rw [h,cat]; exact le_self_add,h⟩

def spot (w : T m) (i : m.X) (x : T m) :=
  ∃ v : T m, size v ≤ size w ∧ ∃ q : T m, size q ≤ size w ∧
    splitHere v ∧ legal x ∧ w = snoc v x ⋄ q ∧ size (snoc v x) = i

theorem spot_iff : spot w i x ↔ Written w i x := by
  constructor
  · rintro ⟨v,_,q,_,h,g,d,rfl⟩
    obtain ⟨u,b,e,a,_⟩ := (At.whole w).segment
      (show (S0 m).segment w v x from ⟨split_iff.mp h,g,q,d⟩)
    exact ⟨u,b,(b.position a e).left_size.symm,a⟩
  rintro ⟨u,g,rfl,a⟩
  obtain ⟨v,e⟩ := at_exists w (nn u.start) (g.le.trans g.hi.le)
  obtain ⟨h,b,q,d⟩ := g.segment a e (At.whole w) g.hi
  change w = snoc v x ⋄ q at d
  exact ⟨v,e.left_size.le.trans (g.le.trans g.hi.le),q,by rw [d,cat]; exact le_add_self,
    split_iff.mpr h,b,d,(g.position a e).left_size⟩

theorem line_size (h : Written w i x) : size x ≤ size w := by
  obtain ⟨u,g,rfl,a⟩ := h
  exact member_size (g.member a (At.whole w) g.hi)

def agrees (L : MarksOn m) (t : m.X) (xs : List (T m)) (f : T m → T m) (x : T m) :=
  (size x ≤ t → L 4 x.code) ∧ ∀ y ∈ xs, x = y → L 4 (f y).code

theorem agrees_iff (r : Trim.Result t n xs ys f) (p : t < size x → x ∈ xs) :
    agrees L t xs f x ↔ L 4 (f x).code := by
  constructor
  · intro h
    rcases le_or_gt (size x) t with b|b
    · rw [r.small b]; exact h.1 b
    exact h.2 x (p b) rfl
  · intro g
    refine ⟨fun b => ?_,fun y _ e => e ▸ g⟩
    rwa [r.small b] at g

variable {A : Type} [Variables m A] [Boxed m A] {v : A → T m}

theorem read (h : m.E (fun x => L 4 x)) (a : WD v) :
    m.E (fun z => L 4 (v z).code) := by
  apply a.code.use (r := fun _ x => L 4 x)
  intro b
  obtain ⟨q,g,d⟩ := h b
  exact ⟨_,g.pre (Local.last _),fun x u => d _ u.2⟩

theorem agrees_elem (h : m.E (fun x => L 4 x)) (a : WD v) :
    m.E (fun z => agrees L t xs f (v z)) := by
  apply ((a.size.le (Dfn.const t)).imp (read h a)).and
  induction xs with
  | nil =>
    simp only [List.not_mem_nil,false_implies,implies_true]
    exact (Scan.prop _).elem
  | cons y l ih =>
    simp only [List.forall_mem_cons]
    exact ((a.eq (WD.fixed _)).imp (Scan.prop _).elem).and ih

def fails (w : T m) (L : MarksOn m) (t : m.X) (xs : List (T m)) (f : T m → T m) (i : m.X) :=
  ∃ x : T m, size x ≤ size w ∧ spot w i x ∧ ¬agrees L t xs f x

theorem fails_elem (h : m.E (fun x => L 4 x)) : m.E (fails w L t xs f) := by
  unfold fails
  apply WD.ex (Dfn.const _)
  apply E.and
  · unfold spot splitHere snoc
    words_elem
  exact (agrees_elem h (WD.text (Part.id m).snd.term)).neg

end ReplayScan

end
end Rank.Gap.Check
