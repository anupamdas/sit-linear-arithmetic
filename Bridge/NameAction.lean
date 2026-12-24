import Bridge.NameEmit

/-!
# One complete row of the unary name program

A row emits up to three standard blocks. A leading zero emits nothing.
The two flag updates precede the optional separation block.
-/
namespace SIT.Sharp.Recast.Names
variable [View]
open QNames FragModal Semantics Words Form FragDef
open Syntax (block printed)
noncomputable section
variable {m : World} {W : List Nat} {q x y : m.R.Word}
    {z t b c a : Bool} {Z B R i j u v : m.D}

def advanceWord (W : List Nat) (z b : Bool) (x : m.R.Word) :=
  if z && !b then x else nextWord W b x

def Has (W : List Nat) (q x : m.R.Word) (z : Bool) :=
  m.stream.member q (certificate z (wrappedWord W x))

def Apart (W : List Nat) (q x y : m.R.Word) :=
  m.stream.member q (separated (wrappedWord W x) (wrappedWord W y))

def Seen (W : List Nat) (m : World) (Z B R i j : m.D) (q : m.R.Word) :=
  ∃ x, Raw W m Z B R i x ∧ ∃ y, Raw W m Z B R j y ∧
    (∀ z, Flag m.O i z → Has W q x z) ∧
    (∀ t, Flag m.O j t → Has W q y t) ∧
    (i ≠ j → Apart W q x y)

theorem Has.stay (h : Has W q x z) (v : m.R.Word) : Has W (q ⋄ v) x z :=
  m.stream.member_left h

omit [View] in
theorem Apart.stay (h : Apart W q x y) (v : m.R.Word) : Apart W (q ⋄ v) x y :=
  m.stream.member_left h

theorem Raw.advanceWord (g : Budget.Block m.h (m.O.len Z) B R)
    (_hi : m.O.le (m.O.len i) B) (hu : m.O.le (m.O.len u) B)
    (h : Raw W m Z B R i x) (f : Flag m.O i z) (e : u=Sharp.Names.twice m.O b i) :
    Raw W m Z B R u (advanceWord W z b x) := by
  have fl : Flag m.O u (z && !b) := e.symm ▸ f.digit m.h b
  unfold Names.advanceWord
  split
  · rename_i h0
    have z0 := (Bool.and_eq_true _ _).mp h0
    have iz := f.mpr z0.1
    have uz := fl.mpr h0
    rw [uz,← iz]
    exact h
  · rename_i nz
    obtain ⟨eh,bit⟩ := Names.split (m:=m) e
    apply Raw.next g (fun t => nz (fl.mp t)) hu bit
    rwa [eh]

namespace Programs
variable (p : Programs W)

def one (z b : Bool) (x : m.R.Word) : m.R.Word :=
  if z && !b then m.stream.empty else block (fun _ : Bool => x) (p.digit z b)

def compare (z t b c a : Bool) (x y : m.R.Word) : m.R.Word :=
  if (z && !b) != (t && !c) then
    block (args (advanceWord W z b x) (advanceWord W t c y)) (p.flags (z && !b))
  else if b != c then block (args x y) (p.unequal b c)
  else if a then block (args x y) (p.equal b)
  else m.stream.empty

def run (z t b c a : Bool) (x y : m.R.Word) : m.R.Word :=
  p.one z b x ⋄ p.one t c y ⋄ p.compare z t b c a x y

def init (m : World) := block (fun _ : Bool => m.R.word (word initialBody)) p.first

theorem init_ok (g : Budget.Block m.h (m.O.len Z) B R) :
    Good (p.init m) ∧ Seen W m Z B R m.O.zero m.O.zero (p.init m) := by
  have h := p.start (m:=m) (q:=m.stream.empty) m.stream.good_empty
  rw [leftId] at h
  have f (z) (t : Flag m.O m.O.zero z) : Has W (p.init m) (m.R.word (word initialBody)) z := by
    rw [t.mp rfl]
    exact m.stream.accept_member _ h
  exact ⟨h.1,_,Raw.start g W,_,Raw.start g W,f,f,fun ne => False.elim (ne rfl)⟩

theorem one_ok (hq : Good q) (hx : Valid x) (h : Has W q x z) (b : Bool) :
    Good (q ⋄ p.one z b x) ∧ Has W (q ⋄ p.one z b x) (advanceWord W z b x) (z && !b) := by
  unfold one advanceWord
  by_cases e : (z && !b)=true
  · have eq := (Bool.and_eq_true _ _).mp e
    rw [if_pos e,if_pos e,rightId,e,← eq.1]
    exact ⟨hq,h⟩
  rw [if_neg e,if_neg e]
  have t := p.advance hq hx h b
  exact ⟨t.1,m.stream.accept_member _ t⟩

theorem compare_ok (hq : Good q) (hx : Valid x) (hy : Valid y)
    (fx : Flag m.O i z) (fy : Flag m.O j t) (fa : a=true ↔ i≠j)
    (hu : u=Sharp.Names.twice m.O b i) (hv : v=Sharp.Names.twice m.O c j)
    (left : Has W q (advanceWord W z b x) (z && !b))
    (right : Has W q (advanceWord W t c y) (t && !c))
    (diff : i≠j → Apart W q x y) :
    Good (q ⋄ p.compare z t b c a x y) ∧
      (u≠v → Apart W (q ⋄ p.compare z t b c a x y)
        (advanceWord W z b x) (advanceWord W t c y)) := by
  have ux : Flag m.O u (z && !b) := hu.symm ▸ fx.digit m.h b
  have vy : Flag m.O v (t && !c) := hv.symm ▸ fy.digit m.h c
  unfold compare
  by_cases neq : (z && !b) ≠ (t && !c)
  · rw [if_pos (bne_iff_ne.mpr neq)]
    have e : (t && !c) = !(z && !b) := by cases h : (z && !b) <;>
      cases h' : (t && !c) <;> simp_all
    have vx : Valid (advanceWord W z b x) := by unfold advanceWord; split; exact hx; exact hx.next _ _
    have vv : Valid (advanceWord W t c y) := by unfold advanceWord; split; exact hy; exact hy.next _ _
    rw [e] at right
    have h := p.opposite hq vx vv left right
    exact ⟨h.1,fun _ => m.stream.accept_member _ h⟩
  have eq := Classical.not_not.mp (show ¬((z && !b) ≠ (t && !c)) from neq)
  rw [if_neg (fun h => neq (bne_iff_ne.mp h))]
  by_cases ne : b≠c
  · rw [if_pos (bne_iff_ne.mpr ne)]
    have h := p.last hq hx hy ne
    refine ⟨h.1,fun d => ?_⟩
    have nz : (z && !b) ≠ true := fun f => d ((ux.mpr f).trans (vy.mpr (eq ▸ f)).symm)
    rw [advanceWord,advanceWord,if_neg nz,if_neg (fun h => nz (eq.trans h))]
    exact m.stream.accept_member _ h
  have bc : b=c := Classical.byContradiction ne
  subst c
  rw [if_neg (fun h => ne (bne_iff_ne.mp h))]
  split
  · rename_i hn
    have h := p.same hq hx hy (diff (fa.mp hn)) b
    refine ⟨h.1,fun d => ?_⟩
    have nz : (z && !b) ≠ true := fun f => d ((ux.mpr f).trans (vy.mpr (eq ▸ f)).symm)
    rw [advanceWord,advanceWord,if_neg nz,if_neg (fun h => nz (eq.trans h))]
    exact m.stream.accept_member _ h
  · rename_i hn
    rw [rightId]
    have ij : i=j := Classical.byContradiction (fun h => hn (fa.mpr h))
    rw [ij] at hu
    exact ⟨hq,fun d => False.elim (d (hu.trans hv.symm))⟩

end Programs
end
end SIT.Sharp.Recast.Names
