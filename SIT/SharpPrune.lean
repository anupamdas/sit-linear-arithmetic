import SIT.SharpFactors

/-!
# Preservation by the actual guard-aware marking and default replacement

The table records literal pairs. A direct constructor equation is
required only at marked keys. The guarded universal case uses the
fixed standard depth of the guard to prove that the guard is copied
literally. Induction over arbitrary table entries uses the sharp
factor principle with two separate sets of census parameters.
-/
namespace SIT.Sharp.Mark
open FragDef Words Grammar Semantics
open FragCheck.Pattern (Occurs)
open Syntax (matrix_neg matrix_imp matrix_equiv matrix_bd matrix_all)
open FragPresentation (Clean)
noncomputable section
variable {m : World} {a a' b b' x y g p t : m.R.Word} {L : Fm} {d : Nat}

def fallback (m : World) := m.R.word (word (.atom (.eq 0 0)))

inductive Copy (S : m.R.Word → m.R.Word → Prop) : m.R.Word → m.R.Word → Prop
  | same {a} : Copy S a a
  | neg {a a'} : S a a' → Copy S (m.R.word [.neg] ⋄ a) (m.R.word [.neg] ⋄ a')
  | imp {a a' b b'} : S a a' → S b b' →
      Copy S (m.R.word [.imp] ⋄ a ⋄ b) (m.R.word [.imp] ⋄ a' ⋄ b')
  | iff {a a' b b'} : S a a' → S b b' →
      Copy S (m.R.word [.iff] ⋄ a ⋄ b) (m.R.word [.iff] ⋄ a' ⋄ b')
  | bd {a a' x y} : S a a' → x.isName → y.isName →
      Copy S (m.R.word [.bd] ⋄ x ⋄ y ⋄ a) (m.R.word [.bd] ⋄ x ⋄ y ⋄ a')
  | all {a a' x} : S a a' → x.isName →
      Copy S (m.R.word [.all] ⋄ x ⋄ a) (m.R.word [.all] ⋄ x ⋄ a')

variable {S : m.R.Word → m.R.Word → Prop} {M : m.R.Word → Prop}

structure Copies (M : m.R.Word → Prop) (S : m.R.Word → m.R.Word → Prop) : Prop where
  src : ∀ {a b}, S a b → tallies.form m a
  marked : ∀ {a b}, S a b → M a → Copy S a b
  unmarked : ∀ {a b}, S a b → ¬M a → b = fallback m

theorem Copies.fixed (h : Copies M S) (s : S a a') {k : Nat}
    (full : ∀ {p d}, pick p a d → M d ∧ p.length < k) : a' = a := by
  induction k generalizing a a' with
  | zero => exact (Nat.not_lt_zero _ (full (p := []) (d := a) rfl).2).elim
  | succ k ih =>
    have child {i : Bool} {c d : m.R.Word} (hcd : S c d)
        (hc : Mark.child i a c) : d = c := by
      apply ih hcd
      intro p b reach
      have t := full (p := i::p) (d := b) ⟨c,hc,reach⟩
      exact ⟨t.1,Nat.lt_of_succ_lt_succ t.2⟩
    cases h.marked s (full (p := []) (d := a) rfl).1 with
    | same => rfl
    | neg q =>
      rw [child q (neg_child (h.src q))]
    | imp q r =>
      rw [child q (imp_child (h.src q) (h.src r) false),
          child r (imp_child (h.src q) (h.src r) true)]
    | iff q r =>
      rw [child q (iff_child (h.src q) (h.src r) false),
          child r (iff_child (h.src q) (h.src r) true)]
    | all q hx =>
      rw [child q (all_child hx (h.src q))]
    | bd q hx hy =>
      rw [child q (bd_child hx hy (h.src q))]

private theorem bad_tag {d : Tok} {u v : m.R.Word} (h : d ≠ .imp)
    (e : m.R.word [d] ⋄ u = m.R.word [.imp] ⋄ v) : False :=
  h (List.cons.inj (m.R.word_inj (FragWord.Word.same_cut m.ind e rfl).1)).1

theorem Copies.imp (h : Copies M S) (s : S a a') (mark : M a)
    (eq : a = m.R.word [.imp] ⋄ g ⋄ b) (hg : tallies.form m g) :
    a = a' ∨ ∃ u v, a' = m.R.word [.imp] ⋄ u ⋄ v ∧ S g u ∧ S b v := by
  cases h.marked s mark with
  | same => exact Or.inl rfl
  | imp q r =>
    obtain ⟨rfl,rfl⟩ := (h.src q).prefix hg (m.stream.leftCancel eq)
    exact Or.inr ⟨_,_,rfl,q,r⟩
  | _ => exact (bad_tag (by decide) eq).elim

private theorem at_head (t : Tok) (h : Occurs m.stream a b) :
    Occurs m.stream a (m.R.word [t] ⋄ b) ∧
      m.R.LT a.scale (m.R.word [t] ⋄ b).scale := by
  obtain ⟨l,r,e⟩ := h
  refine ⟨(show Occurs m.stream a b from ⟨l,r,e⟩).right _,?_⟩
  have q : m.M.le a.scale b.scale := by
    rw [e]
    exact m.R.trans (FragWord.Word.left_le_cat_scale m.ind _ r)
      (FragWord.Word.right_le_cat_scale m.ind l _)
  exact m.R.lt_of_le_of_lt q (FragWord.Word.right_lt_cat_scale m.ind _ _ (One.ne rfl))

def Preserves (L : Fm) (a b : m.R.Word) : Prop :=
  tallies.form m b ∧ (Syntax.matrix tallies L m a → Syntax.matrix tallies L m b)

private theorem default_ok (L : Fm) (m : World) : Syntax.matrix tallies L m (fallback m) := by
  rw [fallback,Syntax.matrix_standard,← levelZero_admits]
  exact ⟨rfl,trivial,by decide⟩

theorem Copies.step (h : Copies (Mark.marked L p d) S) (cl : Clean L) (s : S a a')
    (ih : ∀ {b b'}, S b b' → (Occurs m.stream b a ∧ m.R.LT b.scale a.scale) →
      Occurs m.stream b' a' → Preserves L b b') : Preserves L a a' := by
  by_cases mark : Mark.marked L p d a
  · cases h.marked s mark with
    | same => exact ⟨h.src s,id⟩
    | neg q =>
      have u := ih q (at_head _ (.self _ _)) ((Occurs.self _ _).right _)
      exact ⟨tallies.form_neg u.1,fun k => (matrix_neg u.1).mpr (u.2 ((matrix_neg (h.src q)).mp k))⟩
    | imp q r =>
      have u := ih q (at_head _ ((Occurs.self _ _).left _)) (((Occurs.self _ _).left _).right _)
      have v := ih r (at_head _ ((Occurs.self _ _).right _)) (((Occurs.self _ _).right _).right _)
      refine ⟨tallies.form_imp u.1 v.1,fun k => (matrix_imp u.1 v.1).mpr ?_⟩
      obtain ⟨a,b⟩ := (matrix_imp (h.src q) (h.src r)).mp k
      exact ⟨u.2 a,v.2 b⟩
    | iff q r =>
      have u := ih q (at_head _ ((Occurs.self _ _).left _)) (((Occurs.self _ _).left _).right _)
      have v := ih r (at_head _ ((Occurs.self _ _).right _)) (((Occurs.self _ _).right _).right _)
      refine ⟨tallies.form_iff_tag u.1 v.1,fun k => (matrix_equiv u.1 v.1).mpr ?_⟩
      obtain ⟨a,b⟩ := (matrix_equiv (h.src q) (h.src r)).mp k
      exact ⟨u.2 a,v.2 b⟩
    | bd q hx hy =>
      have u := ih q (at_head _ (((Occurs.self _ _).right _).right _))
        ((((Occurs.self _ _).right _).right _).right _)
      exact ⟨tallies.form_bd hx hy u.1,fun k => (matrix_bd k).elim⟩
    | all q hx =>
      have u := ih q (at_head _ ((Occurs.self _ _).right _))
        (((Occurs.self _ _).right _).right _)
      refine ⟨tallies.form_all hx u.1,fun k => ?_⟩
      obtain ⟨g,b,rfl,hg,hb⟩ := (matrix_all cl hx).mp k
      obtain ⟨im,inside⟩ := closure mark hg hb.1
      rcases h.imp q im rfl (Syntax.guard_form hg) with rfl|⟨g',b',rfl,tg,tb⟩
      · exact k
      have same : g' = g := h.fixed tg (k := Marking.guardHeight L + 7)
        (fun j => ⟨inside j,Nat.lt_succ_of_le ((guard_frame hg).2 j)⟩)
      subst g'
      have v := ih tb (at_head _ ((((Occurs.self _ _).right _).right _).right _))
        (((((Occurs.self _ _).right _).right _).right _).right _)
      exact (matrix_all cl hx).mpr ⟨g,b',rfl,hg,v.2 hb⟩
  · rw [h.unmarked s mark]
    exact ⟨(default_ok L m).1,fun _ => default_ok L m⟩

variable {Γ : Ctx m.D} {σ : Val m.D} {z : Γ.X}

theorem Copies.preserve (h : Copies (Mark.marked L p d) S) (cl : Clean L) (hz : Γ.sat σ z)
    (ds : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a b : WFn m.h Δ},
      Counted m Δ a → Counted m Δ b → Pred m.O Δ (fun y => S (a y) (b y))) (s : S a b) :
    Preserves L a b := by
  apply Counted.withWord (m := m) hz a
  intro Δ r e τ y hy ha
  apply Counted.withWord (m := m) hy b
  intro Θ v f ν w hw hb
  let Q (a' : m.R.Word) := ∀ b', Occurs m.stream b' b → S a' b' → Preserves L a' b'
  have test {Ξ : Ctx m.D} {q : Ξ.X → Θ.X} (u : Ext Ξ Θ q) {c : WFn m.h Ξ}
      (hc : Counted m Ξ c) : Pred m.O Ξ (fun j => Q (c j)) := by
    apply (hb.lift u).allFactor (P := fun j l => S (c j) l → Preserves L (c j) l)
    intro Λ t g l hl
    exact (ds (e.comp (f.comp (u.comp g))) (hc.lift g) hl).imp
      (hl.form.and (((hc.lift g).matrix L).imp (hl.matrix L)))
  have next (c : m.R.Word) (_ : Occurs m.stream c a)
      (ih : ∀ v, Occurs m.stream v c → m.R.LT v.scale c.scale → Q v) : Q c := by
    intro l h' s'
    exact h.step cl s' (fun j w k => ih _ w.1 w.2 _ (k.trans h') j)
  exact (ha.lift f).inductFactor hw (P := fun _ => Q) test next b (.self _ _) s

theorem Copies.preserve_table (h : Copies (Mark.marked L p d) (m.stream.lookup t)) (cl : Clean L)
    (s : m.stream.lookup t a b) : Preserves L a b := by
  have init : (Sharp.base m.D).sat (fun _ => m.O.zero) () := trivial
  apply Ctx.withWord (H := m.h) init t
  intro Γ r e σ z hz ht
  refine h.preserve cl hz ?_ s
  intro Δ u v a b ha hb
  exact ((WordDef.ofNum ht).lift v).lookup ha.toWordDef hb.toWordDef

end
end SIT.Sharp.Mark
