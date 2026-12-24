import SIT.Internal

/-!
# Moving a bounded witness through an equality guard

The indices 0 and 1 denote variables. The final existence axiom says
that an assignment to variable 0 can be chosen equal to variable 1.
-/

namespace SIT.Transport

open Form

def within (w t : Nat) (a : Fm) : Fm := neg (bd w t (neg a))

def atOne (a : Fm) : Fm := all 0 (imp (Form.eq 0 1) a)

def point (w t : Nat) (a : Fm) : Fm := conj (atom (.le w t)) a

variable {b : List Fm} {a : Fm}

/-- Expose the comparison and the witness in a bounded existential. -/
theorem witness : Provable b (imp (within 6 7 a) (ex 6 (point 6 7 a))) := by
  let d := HProp.hilbertModal b Empty
  let g : Fm := imp (atom (.le 6 7)) (neg a)
  have hb := d.bd 6 7 (neg a) (by decide)
  have back := d.mp (d.iR _ _) hb
  exact d.mp (d.cp _ _) (d.chain (d.allMono (d.doubleNegElim g) 6) back)

/-- The reverse direction uses the same bounded-quantifier axiom. -/
theorem introWithin : Provable b (imp (ex 6 (point 6 7 a)) (within 6 7 a)) := by
  let d := HProp.hilbertModal b Empty
  let g : Fm := imp (atom (.le 6 7)) (neg a)
  have hb := d.bd 6 7 (neg a) (by decide)
  have forward := d.mp (d.iL _ _) hb
  exact d.mp (d.cp _ _) (d.chain forward (d.allMono (d.doubleNegIntro g) 6))

/-- A witness at the value of variable 1 stays a witness after the
    equality guard is moved inside the existential. -/
theorem transport (hwf : a.WF) (hf : 1 ∉ a.vars) :
    Provable b (imp (atOne (within 6 7 a)) (ex 6 (atOne (point 6 7 a)))) := by
  let d := HProp.hilbertModal b Empty
  let r : Fm := Form.eq 0 1
  let p := point 6 7 a
  let q := atOne p
  let E := ex 6 q
  let G := atOne (within 6 7 a)
  have va := Provable.vac_of_fresh (b := b) hwf (fresh_of_not_mem_vars hf)
  have vp : Provable b (imp p (all 1 p)) :=
    d.vac_neg (d.vac_imp (d.atomVac (.le 6 7) 1 (by decide)) (d.vac_neg va))
  have guarded : Provable b (imp r (imp p q)) :=
    d.chain (.ax (.ax12 0 1 p)) (d.pre vp q)
  have first : Provable b (imp p (imp r E)) :=
    d.chain (d.swap guarded) (d.post (Internal.into_ex q 6) r)
  have v6 : Provable b (imp E (all 6 E)) := d.vac_neg (d.four 6 (neg q))
  have v0 : Provable b (imp E (all 0 E)) :=
    d.vac_neg (d.vac_all 6 (Or.inr (d.vac_neg (d.four 0 (imp r p)))))
  have erase6 := Internal.eliminate first
    (d.vac_imp (d.atomVac (.eq 0 1) 6 (by decide)) v6)
  have fromBound : Provable b (imp r (imp (within 6 7 a) E)) :=
    d.swap (d.chain witness erase6)
  have atBound : Provable b (imp r (imp G (within 6 7 a))) :=
    d.swap (d.t 0 (imp r (within 6 7 a)))
  have step : Provable b (imp r (imp G E)) :=
    d.under (d.chain fromBound (d.swap (d.composition G (within 6 7 a) E))) atBound
  have erase0 := Internal.eliminate step
    (d.vac_imp (d.four 0 (imp r (within 6 7 a))) v0)
  exact erase0.mp (.ax (.den 0 1 (by decide)))

end SIT.Transport
