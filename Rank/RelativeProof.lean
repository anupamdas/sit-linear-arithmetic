import Rank.BinaryCost

/-!
# Proofs which may refer to an earlier line
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {P Q : Type} {f : P → T m} {A B : Form P}


open Form

def After (s : m.X) (p q : T m) :=
  ∀ u, holds u → has u p → ∃ v, Tiny s (size v) ∧ proves (u ⋄ v) q

theorem After.free (p : T m) (h : Brief s q) : After s p q := by
  obtain ⟨v,g,d⟩ := h
  intro u l _
  obtain ⟨e,c,w,j,k⟩ := d
  refine ⟨v,g,join_holds l e,c,u ⋄ w,(S0 m).break_cat l.1 j,?_⟩
  unfold Sharp.join
  rw [k]
  repeat rw [(S0 m).assoc]

theorem After.detachment (h : After s w (im p q)) (a : After s w p)
    (f : Formed q) (u : Tiny s (size q)) (b : Large s) : After s w q := by
  intro x k t
  obtain ⟨y,l,d⟩ := h x k t
  obtain ⟨z,g,e⟩ := a _ d.1 ((S0 m).member_left t)
  have p' := (S0 m).member_left (q := z) (conclusion d)
  refine ⟨snoc (y ⋄ z) q,?_,?_⟩
  · rw [snoc_len,cat]
    exact (((l.add g).add u).add (tiny_one b))
  rw [snoc,← Sharp.assoc,← Sharp.assoc,← Sharp.assoc]
  exact (S0 m).accept_snoc _ e.1 f.1.1.1 ⟨f,.inr (.inl ⟨p,conclusion e,p'⟩)⟩

theorem After.generalize (h : After s w p) (i : ℕ) (f : Formed (al (letter m i) p))
    (t : Tiny s (size (al (letter m i) p))) (b : Large s) :
    After s w (al (letter m i) p) := by
  intro x k e
  obtain ⟨y,l,d⟩ := h x k e
  refine ⟨snoc y (al (letter m i) p),?_,?_⟩
  · rw [snoc_len]; exact (l.add t).add (tiny_one b)
  rw [snoc,← Sharp.assoc,← Sharp.assoc]
  exact (S0 m).accept_gen (lab m) (v := letter m i) d (letter_name m i) f f.1.1.1 rfl

def Follows (s : m.X) (w : T m) (f : P → T m) (A : Form P) := After s w (ink f A)

theorem Batch.follows (l : Batch s f) (w : T m) : HProp.Modal (Follows s w f) where
  mp {_ B} p q := After.detachment p q (l.form B) (tiny_ink l.large l.fits B) l.large
  gen i A p := After.generalize p i (l.form (all i A)) (tiny_ink l.large l.fits (all i A)) l.large
  k A B := After.free _ (l.modal.k A B)
  s A B C := After.free _ (l.modal.s A B C)
  cl A B := After.free _ (l.modal.cl A B)
  dist i A B := After.free _ (l.modal.dist i A B)
  t i A := After.free _ (l.modal.t i A)
  four i A := After.free _ (l.modal.four i A)
  comm i j A := After.free _ (l.modal.comm i j A)
  five i A := After.free _ (l.modal.five i A)
  iL A B := After.free _ (l.modal.iL A B)
  iR A B := After.free _ (l.modal.iR A B)
  iI A B := After.free _ (l.modal.iI A B)
  atomVac a x y := After.free _ (l.modal.atomVac a x y)
  bd x y a e := After.free _ (l.modal.bd x y a e)

theorem Batch.self (l : Batch s f) (A : Form P) :
    Follows s (ink f A) f A := by
  intro x k e
  obtain ⟨y,u,g⟩ := After.free _ (l.modal.identity A) x k e
  refine ⟨snoc y (ink f A),?_,?_⟩
  · rw [snoc_len]; exact (u.add (tiny_ink l.large l.fits _)).add (tiny_one l.large)
  rw [snoc,← Sharp.assoc,← Sharp.assoc]
  exact (S0 m).accept_snoc _ g.1 (l.form _).1.1.1
    ⟨l.form _,.inr (.inl ⟨_,(S0 m).member_left e,conclusion g⟩)⟩


end
end Rank.Gap

