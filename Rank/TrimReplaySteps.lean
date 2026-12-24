import Rank.TrimReplayScan

/-!
# Replay in the labelled structure

For a counterexample take the least numerical endpoint using only
the bounded test from TrimReplayScan. Earlier lines and provided
standard axioms share the same interface.
-/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain
open Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {x y z a b c p w : T m} {t n s i j : m.X}
  {xs ys : List (T m)} {f : T m → T m} {L : MarksOn m} {ps fs : List Fm}

namespace ReplayScan

theorem standard_size (big : Large t) (A : Fm) : size (Warp.std m A) ≤ t := by
  rw [Warp.std,sw]
  exact (big _).le

theorem covered_self (q : Covers L x) : L 0 x.code :=
  q _ (FragCheck.Pattern.Occurs.self _ _)

structure Setup (L : MarksOn m) (ps fs : List Fm) (w : T m)
    (t n : m.X) (xs ys : List (T m)) (f : T m → T m) : Prop where
  big : Large t
  allLong : ∀ x, x ∈ xs ↔ t < size x ∧ ∃ i, Written w i x
  map : Trim.Result t n xs ys f
  accept : Accepts L ps fs
  small : ∀ x, size x ≤ t → Covers L x
  extra : ∀ x, Trim.Built n ys x → Covers L x

namespace Setup
variable (D : Setup L ps fs w t n xs ys f)
include D

theorem long (h : Written w i x) (g : t < size x) : x ∈ xs :=
  (D.allLong x).mpr ⟨g,i,h⟩

theorem covers (h : Written w i x) : Covers L (f x) := by
  rcases le_or_gt (size x) t with b|b
  · rw [D.map.small b]; exact D.small x b
  exact D.extra _ (D.map.built (D.long h b))

theorem ax (h : Written w i x) (g : (lab m).ax x) : (lab m).ax (f x) := by
  rcases le_or_gt (size x) t with b|b
  · rwa [D.map.small b]
  exact D.map.ax (D.long h b) g

theorem imp (h : Prior ps w i (im x y)) (u : Formed x) (v : Formed y) :
    f (im x y) = im (f x) (f y) := by
  rcases le_or_gt (size (im x y)) t with b|b
  · rw [D.map.small b]
    rw [im,cat,cat] at b
    rw [D.map.small (le_self_add.trans (le_add_self.trans b) : size x ≤ t),
      D.map.small (le_add_self.trans (le_add_self.trans b) : size y ≤ t)]
  rcases h with ⟨A,_,g⟩|⟨j,_,a⟩
  · exact (b (g.symm ▸ standard_size D.big A)).elim
  exact D.map.mp (D.long a b) u v

theorem all (h : Written w i (al x y)) (u : x.isName) (v : Formed y) :
    f (al x y) = al x (f y) := by
  rcases le_or_gt (size (al x y)) t with b|b
  · rw [D.map.small b]
    rw [al,cat,cat] at b
    rw [D.map.small (le_add_self.trans (le_add_self.trans b) : size y ≤ t)]
  exact D.map.gen (D.long h b) u v

theorem replay (test : m.E (fun x => L 4 x))
    (proof : From (halfRating (level m)) ps w z) (line : Written w i x) : L 4 (f x).code := by
  by_contra g
  have bad : fails w L t xs f i :=
    ⟨x,line_size line,spot_iff.mpr line,mt (agrees_iff D.map (D.long line)).mp g⟩
  obtain ⟨j,_,⟨u,_,b,r⟩,prev⟩ := (fails_elem test).least bad
  have a := spot_iff.mp b
  apply r
  apply (agrees_iff D.map (D.long a)).mpr
  have valid {v : T m} (q : Prior ps w j v) :
      Formed v ∧ L 0 (f v).code ∧ L 4 (f v).code := by
    rcases q with ⟨A,d,rfl⟩|⟨k,small,h⟩
    · have l := standard_size D.big A
      rw [D.map.small l]
      have c := covered_self (D.small _ l)
      exact ⟨Sharp.Grammar.tallies.form_word _,c,D.accept.inc A d c⟩
    refine ⟨(proof.steps _ _ h).1,covered_self (D.covers h),?_⟩
    apply (agrees_iff D.map (D.long h)).mp
    exact by_contra fun ng => prev k small ⟨v,line_size h,spot_iff.mpr h,ng⟩
  obtain ⟨form,reason⟩ := proof.steps _ _ a
  rcases reason with h | ⟨v,d,e⟩ | ⟨v,q,d,e,rfl⟩
  · exact D.accept.ax _ (D.covers a) (D.map.forms form) (D.ax a h)
  · obtain ⟨vv,c,y⟩ := valid d
    change Prior ps w j (im v u) at e
    have major := (valid e).2.2
    rw [D.imp e vv form] at major
    have z := D.covers a
    exact D.accept.mp _ _ c (covered_self z) (D.map.forms form) z y major
  · obtain ⟨vv,_,y⟩ := valid e
    have z := D.covers a
    rw [D.all a d vv] at z ⊢
    exact D.accept.gen _ _ z d y

end Setup

end ReplayScan

end
end Rank.Gap.Check
