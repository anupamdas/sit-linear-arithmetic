import SIT.SharpWordSlots
import SIT.SharpGuardWord
import SIT.SharpWellBounds

/-!
# Sharp recognition of all guards and variable restrictions

The word reads in these tests are cuts of fixed words or expressions
assembled from such cuts. The only variable-length quantifiers needed
here range over token positions.
-/
namespace SIT.Sharp.WordDef
open FragDef Words Syntax Syntax.GuardTests MatrixScan
open ModelSchema (Expr)
variable {m : World} {Γ : Ctx m.D} {x a b g : WFn m.h Γ}

theorem active_def (hx : WordDef m Γ x) : Pred m.O Γ (fun y => Active (x y)) :=
  hx.isName.and (((hx.eq (WordDef.word m Γ (varWord 1))).neg).and
    (((hx.eq (WordDef.word m Γ (varWord 2))).neg).and
      (((hx.eq (WordDef.word m Γ (varWord 3))).neg).and
        (hx.eq (WordDef.word m Γ (varWord 4))).neg)))

theorem arg_def (hx : WordDef m Γ x) (ha : WordDef m Γ a) :
    Pred m.O Γ (fun y => Arg (x y) (a y)) :=
  (active_def ha).and (ha.eq hx).neg

theorem matches_def (hx : WordDef m Γ x) (ha : WordDef m Γ a) (hb : WordDef m Γ b)
    (hg : WordDef m Γ g) (e : Expr) :
    Pred m.O Γ (fun y => matchesE (x y) (a y) (b y) (g y) e) := by
  apply hg.eq
  apply WordDef.expr (ρ := fun y => env (x y) (a y) (b y))
  intro j
  match j with
  | 0 => exact hx
  | 1 => exact ha
  | _+2 => exact hb

theorem unary_def (L : Fm) (hx : WordDef m Γ x) (ha : WordDef m Γ a) (hg : WordDef m Γ g) :
    Pred m.O Γ (fun y => Unary L (x y) (a y) (g y)) := by
  have test := matches_def hx ha ha hg
  exact (test _).or ((test _).or ((test _).or ((test _).or (test _))))

theorem binary_def (L : Fm) (hx : WordDef m Γ x) (ha : WordDef m Γ a) (hb : WordDef m Γ b)
    (hg : WordDef m Γ g) : Pred m.O Γ (fun y => Binary L (x y) (a y) (b y) (g y)) :=
  (matches_def hx ha hb hg _).or ((matches_def hx ha hb hg _).or (matches_def hx ha hb hg _))


theorem guard (L : Fm)
    (hx : WordDef m Γ x) (hg : WordDef m Γ g) :
    Pred m.O Γ (fun y => Guard L (x y) (g y)) := by
  refine (active_def hx).and ((matches_def hx hx hx hg _).or ?_)
  apply hg.factor
  intro Δ r e a ha
  refine (arg_def (hx.lift e) ha).and ((unary_def L (hx.lift e) ha (hg.lift e)).or ?_)
  apply (hg.lift e).factor
  intro Θ s j b hb
  have k := e.comp j
  exact (arg_def (hx.lift k) hb).and (binary_def L (hx.lift k) (ha.lift j) hb (hg.lift k))

theorem tagCut (hx : WordDef m Γ x) (ts : List Tok)
    {P : Γ.X → m.R.Word → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx m.D} {ρ : Δ.X → Γ.X}, Ext Δ Γ ρ →
      ∀ {u v : WFn m.h Δ}, WordDef m Δ u → WordDef m Δ v →
        Pred m.O Δ (fun i => P (ρ i) (u i) (v i))) :
    Pred m.O Γ (fun i => ∃ p r, x i = p ⋄ m.R.word ts ⋄ r ∧ P i p r) := by
  refine (hx.subword (G := fun i p w r => w = m.R.word ts ∧ P i p r)
    (fun {_ _} e {_ _ _} hu hw hv => (hw.eq (.word _ _ _)).and (hp e hu hv))).congr ?_
  intro i
  constructor
  · rintro ⟨p,_,r,he,rfl,h⟩
    exact ⟨p,r,he.trans (assoc ..),h⟩
  · rintro ⟨p,r,he,h⟩
    exact ⟨p,_,r,he.trans (assoc ..).symm,rfl,h⟩

theorem ends (hx : WordDef m Γ x) :
    Pred m.O Γ (fun i => Ends (x i)) := by
  refine (hx.cut (F := fun _ _ v => v = m.R.word [.tick])
    (by intro Δ ρ e u v _ hv; exact hv.eq (.word _ _ _))).neg.congr ?_
  intro i
  constructor
  · exact fun h p he => h ⟨p,_,he,rfl⟩
  · rintro h ⟨p,_,he,rfl⟩
    exact h p he

theorem absent (hx : WordDef m Γ x) :
    Pred m.O Γ (fun i => Absent (x i)) := by
  refine (hx.tagCut (varWord 1) (P := fun _ p _ => Ends p)
    (by intro Δ ρ e u v hu _; exact hu.ends)).neg.congr ?_
  intro i
  exact not_congr (exists_congr fun _ => exists_congr fun _ => and_comm)

theorem wellBounds (hx : WordDef m Γ x) :
    Pred m.O Γ (fun i => WellBounds (x i)) := by
  refine (hx.tagCut [.bd] (P := fun _ _ s => ∃ u z, s = u ⋄ z ∧
    u.isName ∧ ∃ v r, z = v ⋄ r ∧ u = v) ?_).neg.congr ?_
  · intro Δ ρ e p s _ hs
    apply hs.cut
    intro Θ σ f u z hu hz
    apply hu.isName.and
    apply hz.cut
    intro Ξ τ g v r hv _
    exact (hu.lift g).eq hv
  intro i
  apply not_congr
  constructor
  · rintro ⟨p,_,he,u,_,rfl,hu,_,r,rfl,rfl⟩
    exact ⟨p,u,r,hu,he⟩
  · rintro ⟨p,u,r,hu,he⟩
    exact ⟨p,_,he,u,_,rfl,hu,u,r,rfl,rfl⟩

end SIT.Sharp.WordDef
