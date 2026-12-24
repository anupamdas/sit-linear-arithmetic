import Rank.InkBudget

/-!
# Removing finite vacuous prefixes when the bodies have short vacuity proofs
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {P Q : Type} {f : P → T m} {A B : Form P}


open Form Sharp.Recast

namespace Batch
variable (h : Batch s f)
include h

theorem lift (p : FragCalc.Stable Blocks.noInd Blocks.base A) : Proof s f A :=
  h.literal ⟨[],(fun _ e => by cases e),p⟩

theorem mp (p : Proof s f (imp A B)) (q : Proof s f A) : Proof s f B :=
  Brief.mp p q (h.form B)

theorem modal : HProp.Modal (Proof s f) where
  mp p q := h.mp p q
  gen i _ g := Brief.gen g h.large i
  k _ _ := h.lift (.k ..)
  s _ _ _ := h.lift (.s ..)
  cl _ _ := h.lift (.cl ..)
  dist _ _ _ := h.lift (.dist ..)
  t _ _ := h.lift (.t ..)
  four _ _ := h.lift (.four ..)
  comm _ _ _ := h.lift (.comm ..)
  five _ _ := h.lift (.five ..)
  iL _ _ := h.lift (.iL ..)
  iR _ _ := h.lift (.iR ..)
  iI _ _ := h.lift (.iI ..)
  atomVac a x y := h.lift (.fixed (.atomVac a x y))
  bd x y a e := h.lift (.bd x y a e)

theorem wrap (A : Form P) (W : List ℕ)
    (g : ∀ i ∈ W, Proof s f (imp A (all i A))) :
    Proof s f (imp A ((fol P).prefix W A)) := by
  induction W with
  | nil => exact h.modal.identity _
  | cons i l ih =>
    exact h.modal.chain (g i (by simp)) (h.modal.allMono
      (ih (fun j hj => g j (by simp [hj]))) i)

theorem mono (p : Proof s f (imp A B)) (i : ℕ) :
    Proof s f (imp ((fol P).atVar 0 A i) ((fol P).atVar 0 B i)) := by
  unfold Logic.atVar
  split
  · exact p
  exact h.modal.allMono (h.modal.post p (Form.eq 0 i)) 0

end Batch

def Vac (s : m.X) (p : T m) :=
  ∀ i : ℕ, i ≠ 0 → Brief s (im p (al (letter m i) p))

structure Letters (s : m.X) (f : P → T m) : Prop extends Batch s f where
  vac : ∀ j, Vac s (f j)

def insertAt (i : P) := (fol P).atVar 0 (hole i 0)
abbrev write (f : P → T m) (A : Form P) := ink f (A.subst insertAt)
def Told (s : m.X) (f : P → T m) (A : Form P) := Brief s (write f A)

theorem Letters.derive (l : Letters s f) (p : Derive A) (w : A.WF) :
    Told s f A := by
  obtain ⟨ns,t⟩ := p.template 0
  let W := ns.filter (· != 0)
  have a := l.toBatch
  have h : Proof s f (A.subst (SIT.pass W 0)) :=
    a.literal (t W (fun i g q => by simp [W,g,q]))
  apply a.mp (A := A.subst (SIT.pass W 0)) (B := A.subst insertAt) _ h
  apply a.modal.eqv_fwd
  refine a.modal.congr_subst A w _ _ ?_
  intro i j
  apply a.modal.eqv_intro
  · exact a.mono (a.lift (FragCalc.Stable.unwrap _ _)) _
  refine a.mono (a.wrap _ W ?_) _
  intro x hx
  exact l.vac i x (by simpa [W] using (List.mem_filter.mp hx).2)


end
end Rank.Gap

