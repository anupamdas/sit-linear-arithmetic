import SIT.FragCheckGuardStandard

/-!
# Local pruning laws on internal guarded formulas

The source and target may both have nonstandard length. For a guarded
binder the implication is preserved and its guard is copied literally.
Only the consequent needs the induction hypothesis about ranks. For a
binder with no recognized guard, the original rank premise cannot arise.
-/
namespace SIT.FragCheck.Guarded
open FragTable FragScan FragMatrixScan FragPresentation Words
open Fold (W parser)
noncomputable section
variable {m : Model} {a a' b b' x y g : W m} {L : Fm} {k : Nat}

local notation "T" => FragScan.Grammar.tallies
local notation "F" => FragScan.Grammar.tallies.form m

structure Typed (a a' : W m) : Prop where
  src : (F) a
  dst : (F) a'
  wf : WellBounds a → WellBounds a'
  fresh : Absent a → Absent a'

def Signs (L : Fm) (k : Nat) (a a' : W m) :=
  ∀ j, j ≤ k → ∀ c, holds m L j c a → holds m L j c a'

def Preserves (L : Fm) (k : Nat) (a a' : W m) :=
  Typed a a' ∧ Signs L k a a'

theorem Preserves.matrix (h : Preserves L k a a') {j : Nat} (hj : j ≤ k)
    (p : matrix m L j a) : matrix m L j a' :=
  ⟨h.1.dst,h.1.wf p.2.1,h.1.fresh p.2.2.1,h.2 j hj true p.2.2.2⟩

theorem Preserves.same (h : (F) a) : Preserves L k a a :=
  ⟨⟨h,h,id,id⟩,fun _ _ _ => id⟩

def fallback (m : Model) := m.R.word (word (.atom (.eq 0 0)))

theorem Preserves.omit (h : (F) a) : Preserves L k a (fallback m) := by
  have t := Fold.printed m (.atom (.eq 0 0))
  have w := (well_bounds_standard m (.atom (.eq 0 0))).mpr trivial
  have v := (Reads.formula m (.atom (.eq 0 0))).absent.mpr (by decide)
  exact ⟨⟨h,t,fun _ => w,fun _ => v⟩,fun _ _ _ _ => atom (.eq 0 0) t _ _ _⟩

theorem Typed.neg (h : Typed a a') :
    Typed (m.R.word [.neg] ⋄ a) (m.R.word [.neg] ⋄ a') := by
  refine ⟨(T).form_neg h.src,(T).form_neg h.dst,?_,?_⟩
  · rw [WellBounds.tag (by decide),WellBounds.tag (by decide)]
    exact h.wf
  · exact fun z => h.dst.scan.neg.absent_iff.mpr (h.fresh (h.src.scan.neg.absent_iff.mp z))

theorem Preserves.neg (h : Preserves L k a a') :
    Preserves L k (m.R.word [.neg] ⋄ a) (m.R.word [.neg] ⋄ a') := by
  refine ⟨h.1.neg,?_⟩
  intro j hj c
  rw [Guarded.neg h.1.neg.src h.1.src,Guarded.neg h.1.neg.dst h.1.dst]
  exact h.2 _ hj _

theorem Typed.pair (h : Typed a a') (z : Typed b b') {d : Tok} (nd : d ≠ .bd)
    (nt : d ≠ .tick) (p : (F) (m.R.word [d] ⋄ a ⋄ b))
    (q : (F) (m.R.word [d] ⋄ a' ⋄ b')) :
    Typed (m.R.word [d] ⋄ a ⋄ b) (m.R.word [d] ⋄ a' ⋄ b') := by
  refine ⟨p,q,?_,?_⟩
  · rw [WellBounds.tag nd,WellBounds.tag nd,WellBounds.cat_iff h.src.closedScan,
      WellBounds.cat_iff h.dst.closedScan]
    exact fun e => ⟨h.wf e.1,z.wf e.2⟩
  · rw [Absent.cat_iff (Ends.token nt),Absent.cat_iff (Ends.token nt),
      Absent.cat_iff h.src.endsScan,Absent.cat_iff h.dst.endsScan]
    exact fun e => ⟨e.1,h.fresh e.2.1,z.fresh e.2.2⟩

theorem Typed.imp (h : Typed a a') (z : Typed b b') :
    Typed (m.R.word [.imp] ⋄ a ⋄ b) (m.R.word [.imp] ⋄ a' ⋄ b') :=
  h.pair z (by decide) (by decide) ((T).form_imp h.src z.src) ((T).form_imp h.dst z.dst)

theorem Preserves.imp (h : Preserves L k a a') (z : Preserves L k b b') :
    Preserves L k (m.R.word [.imp] ⋄ a ⋄ b) (m.R.word [.imp] ⋄ a' ⋄ b') := by
  have t := h.1.imp z.1
  refine ⟨t,?_⟩
  intro j hj c
  rw [Guarded.imp t.src h.1.src z.1.src,Guarded.imp t.dst h.1.dst z.1.dst]
  exact fun e => ⟨h.2 _ hj _ e.1,z.2 _ hj _ e.2⟩

theorem Preserves.iff (h : Preserves L k a a') (z : Preserves L k b b') :
    Preserves L k (m.R.word [.iff] ⋄ a ⋄ b) (m.R.word [.iff] ⋄ a' ⋄ b') := by
  have t := h.1.pair z.1 (d := .iff) (by decide) (by decide)
    ((T).form_iff_tag h.1.src z.1.src) ((T).form_iff_tag h.1.dst z.1.dst)
  refine ⟨t,?_⟩
  intro j hj c
  rw [Guarded.iff t.src h.1.src z.1.src,Guarded.iff t.dst h.1.dst z.1.dst]
  exact fun e => ⟨h.2 _ hj _ e.1,z.2 _ hj _ e.2.1,z.2 _ hj _ e.2.2.1,h.2 _ hj _ e.2.2.2⟩

theorem Typed.bd (h : Typed a a') (hx : x.isName) (hy : y.isName) :
    Typed (m.R.word [.bd] ⋄ x ⋄ y ⋄ a) (m.R.word [.bd] ⋄ x ⋄ y ⋄ a') := by
  refine ⟨(T).form_bd hx hy h.src,(T).form_bd hx hy h.dst,?_,?_⟩
  · rw [WellBounds.bd_iff hx hy,WellBounds.bd_iff hx hy]
    exact fun e => ⟨e.1,h.wf e.2⟩
  · simp only [Absent.cat_iff (Ends.token (by decide : Tok.bd ≠ .tick)),
      Absent.cat_iff (Ends.name hx),Absent.cat_iff (Ends.name hy)]
    exact fun e => ⟨e.1,e.2.1,e.2.2.1,h.fresh e.2.2.2⟩

theorem Preserves.bd (h : Preserves L k a a') (hx : x.isName) (hy : y.isName) :
    Preserves L k (m.R.word [.bd] ⋄ x ⋄ y ⋄ a) (m.R.word [.bd] ⋄ x ⋄ y ⋄ a') := by
  have t := h.1.bd hx hy
  refine ⟨t,?_⟩
  intro j hj c
  rw [Guarded.bd t.src hx hy h.1.src,Guarded.bd t.dst hx hy h.1.dst]
  cases c
  · exact fun e => ⟨e.1,h.2 _ hj _ e.2⟩
  · cases j with
    | zero => exact fun e => (show False from (by have : 2 ≤ 0 := e.1; omega)).elim
    | succ i => exact fun e => ⟨e.1,h.2 i (by omega) _ e.2⟩

theorem Typed.all (h : Typed a a') (hx : x.isName) :
    Typed (m.R.word [.all] ⋄ x ⋄ a) (m.R.word [.all] ⋄ x ⋄ a') := by
  refine ⟨(T).form_all hx h.src,(T).form_all hx h.dst,?_,?_⟩
  · rw [WellBounds.tag (by decide),WellBounds.tag (by decide),
      WellBounds.cat_iff (Closed.name hx),WellBounds.cat_iff (Closed.name hx)]
    exact fun e => ⟨e.1,h.wf e.2⟩
  · intro z
    have r := (Laws.all hx h.src.scan).absent_iff.mp z
    exact (Laws.all hx h.dst.scan).absent_iff.mpr ⟨r.1,h.fresh r.2⟩

theorem Preserves.bind (h : Preserves L k a a') (hx : x.isName) (hg : (F) g) :
    Preserves L k (m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g ⋄ a)
      (m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g ⋄ a') := by
  have t := ((Typed.mk hg hg id id).imp h.1).all hx
  refine ⟨t,?_⟩
  intro j hj c
  rw [Guarded.bind t.src hx hg h.1.src,Guarded.bind t.dst hx hg h.1.dst]
  exact fun z => ⟨z.1,h.2 _ hj _ z.2⟩

def NoGuard (L : Fm) (x a : W m) :=
  ¬∃ g d, a = m.R.word [.imp] ⋄ g ⋄ d ∧ (F) g ∧ Guard L x g ∧ (F) d

theorem Preserves.unrecognized (h : Preserves L k a a') (hx : x.isName)
    (fail : NoGuard L x a) :
    Preserves L k (m.R.word [.all] ⋄ x ⋄ a) (m.R.word [.all] ⋄ x ⋄ a') := by
  refine ⟨h.1.all hx,?_⟩
  intro j _ c e
  obtain ⟨g,d,eq,u,v,w,_⟩ := (Guarded.all (h.1.all hx).src hx _ _ _).mp e
  exact (fail ⟨g,d,eq,u,v,w⟩).elim

end
end SIT.FragCheck.Guarded
