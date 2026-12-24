import SIT.Internal

/-!
# Discharging the two proof witnesses in distribution

The second input uses equality guards to give its code and proof variables
independent names. The pointwise theorem is an actual Hilbert provability
hypothesis. The deduction below removes both guards and discharges both
input witnesses in that same calculus.
-/

namespace SIT.Distribution
open Form

def raw (x p : Nat) (N check : Fm) : Fm :=
  all x (imp N (ex p check))

def guard (x y : Nat) (A : Fm) : Fm :=
  all x (imp (Form.eq x y) A)

def copy (x p y q : Nat) (M check : Fm) : Fm :=
  guard x y (guard p q (conj M check))

variable {b : List Fm} {x p y q : Nat} {N M check A C : Fm}

/-- A fresh variable y can be eliminated from the equality-guarded input.
    Axiom 12 transfers the formula through equality, and the existence of
    a y equal to x discharges that equality. -/
theorem unguard (hyx : y ≠ x)
    (aw : A.WF) (af : A.Fresh y) (cw : C.WF) (cf : C.Fresh y)
    (h : Provable b (imp (guard x y A) C)) :
    Provable b (imp A C) := by
  let d := HProp.hilbertModal b Empty
  have va : Provable b (imp A (all y A)) := .vac_of_fresh aw af
  have vc : Provable b (imp C (all y C)) := .vac_of_fresh cw cf
  have h₁ : Provable b (imp (Form.eq y x) (imp (all y A) (guard x y A))) :=
    d.chain (.ax (.eqSymm y x)) (.ax (.ax12 x y A))
  have h₂ := d.chain h₁ (d.pre va (guard x y A))
  have h₃ := d.chain h₂ (d.post h A)
  exact (Internal.eliminate h₃ (d.vac_imp va vc)).mp (.ax (.den y x hyx))

theorem raw_fresh (nf : ∀ i, i ≠ x → N.Fresh i)
    (kf : ∀ i, i ≠ x → i ≠ p → check.Fresh i) (i : Nat) :
    (raw x p N check).Fresh i := by
  by_cases hx : i = x
  · exact .inl hx
  · refine Or.inr ⟨nf i hx, ?_⟩
    by_cases hp : i = p
    · exact .inl hp
    · exact .inr (kf i hx hp)

/-- The only D2-specific arithmetic obligation is `pointwise`. For an
    implication A → B, take N and M to be the numeral graphs for the codes
    of A → B and A respectively, and C to be the closed box of B. -/
theorem distribute (vars : [x,p,y,q].Nodup)
    (nw : N.WF) (nf : ∀ i, i ≠ x → N.Fresh i)
    (mw : M.WF) (mf : ∀ i, i ≠ x → M.Fresh i)
    (kw : check.WF) (kf : ∀ i, i ≠ x → i ≠ p → check.Fresh i)
    (cw : C.WF) (cf : ∀ i, C.Fresh i)
    (nt : Provable b (ex x N)) (mt : Provable b (ex x M))
    (pointwise : Provable b (imp (conj N check) (imp (copy x p y q M check) C))) :
    Provable b (imp (raw x p N check) (imp (raw x p M check) C)) := by
  let d := HProp.hilbertModal b Empty
  simp at vars
  obtain ⟨⟨hxp,hxy,hxq⟩,⟨hpy,hpq⟩,hyq⟩ := vars
  -- The second input binds both original variables, so it can remain
  -- inside the conclusion while the first input is discharged.
  have dw : (copy x p y q M check).WF := ⟨trivial, trivial, mw, kw⟩
  have dx : (copy x p y q M check).Fresh x := Or.inl rfl
  have dp : (copy x p y q M check).Fresh p :=
    Or.inr ⟨by simp [Form.eq, Fresh, Atom.vars, (Ne.symm hxp), hpy], Or.inl rfl⟩
  have first := Internal.open_box N check x p nt
    (.vac_of_fresh nw (nf p (Ne.symm hxp)))
    (d.vac_imp (.vac_of_fresh dw dx) (.vac_of_fresh cw (cf x)))
    (d.vac_imp (.vac_of_fresh dw dp) (.vac_of_fresh cw (cf p))) pointwise
  -- The remaining conclusion is closed. Remove the two guards in order.
  have ew : (imp (raw x p N check) C).WF := ⟨⟨nw, kw⟩, cw⟩
  have ef (i : Nat) : (imp (raw x p N check) C).Fresh i :=
    ⟨raw_fresh nf kf i, cf i⟩
  have fy : (guard p q (conj M check)).Fresh y :=
    Or.inr ⟨by simp [Form.eq, Fresh, Atom.vars, (Ne.symm hpy), hyq],
      mf y (Ne.symm hxy), kf y (Ne.symm hxy) (Ne.symm hpy)⟩
  have fq : (conj M check).Fresh q :=
    ⟨mf q (Ne.symm hxq), kf q (Ne.symm hxq) (Ne.symm hpq)⟩
  have h₁ := unguard (A := guard p q (conj M check)) (Ne.symm hxy) ⟨trivial, mw, kw⟩ fy ew (ef y) (d.swap first)
  have h₂ := unguard (A := conj M check) (Ne.symm hpq) ⟨mw, kw⟩ fq ew (ef q) h₁
  exact d.swap (Internal.open_box M check x p mt
    (.vac_of_fresh mw (mf p (Ne.symm hxp)))
    (.vac_of_fresh ew (ef x)) (.vac_of_fresh ew (ef p)) h₂)

end SIT.Distribution
