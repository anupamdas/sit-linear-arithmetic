import SIT.Structural

/-! Object-language deductions. All the hypotheses below require actual
    unshared Hilbert derivations. In particular, standard-model truth of
    an implication is never a premise for introduction of a proof. -/
namespace SIT.Internal
open Form
variable {b : List Fm} {A B C : Fm} {x : Nat}

theorem pair (A B : Fm) : Provable b (imp A (imp B (conj A B))) := by
  let d := HProp.hilbert b Empty
  have h : Provable b (imp A (imp (imp A (neg B)) (neg B))) :=
    d.swap (d.identity (imp A (neg B)))
  exact d.chain (d.chain h (d.cp _ _)) (d.pre (d.doubleNegIntro B) _)

theorem eliminate (h : Provable b (imp A C)) (vac : Provable b (imp C (all x C))) :
    Provable b (imp (ex x A) C) := by
  let d := HProp.hilbertModal b Empty
  have hc := d.chain (d.vac_neg vac) (d.allMono (d.mp (d.cp _ _) h) x)
  exact d.chain (d.mp (d.cp _ _) hc) (d.doubleNegElim C)

/-- A proof of A at an arbitrary variable suffices to prove its existential. -/
theorem into_ex (A : Fm) (x : Nat) : Provable b (imp A (ex x A)) := by
  let d := HProp.hilbert b Empty
  exact d.chain (d.doubleNegIntro A) (d.mp (d.cp _ _) (.ax (.t x A.neg)))

/-- The input is represented as ∀x (N(x) → ∃p Check(p,x)).
    This rule takes a pointwise proof with x and p free and discharges them. -/
theorem open_box (N check : Fm) (x p : Nat)
    (total : Provable b (ex x N))
    (vn : Provable b (imp N (all p N)))
    (vx : Provable b (imp C (all x C)))
    (vp : Provable b (imp C (all p C)))
    (h : Provable b (imp (conj N check) C)) :
    Provable b (imp (all x (imp N (ex p check))) C) := by
  let d := HProp.hilbertModal b Empty
  have hc := d.chain (pair N check) (d.post h check)
  have he := eliminate (d.swap hc) (d.vac_imp vn vp)
  have hnc := d.swap he
  have hn := d.chain (.ax (.t x (imp N (ex p check))))
    (d.mp (d.s N (ex p check) C) hnc)
  have hv := d.vac_imp (d.four x (imp N (ex p check))) vx
  exact (eliminate (d.swap hn) hv).mp total

/-- The two antecedents of the single bounded induction scheme in H. -/
def start (I : Fm) := all 0 (imp (atom (.zero 0)) I)
def advance (I : Fm) :=
  all 1 (imp (all 0 (imp (Form.eq 0 1) I)) (all 0 (imp (atom (.succ 1 0)) I)))

/-- A bounded invariant and the outstanding *object theory* proof obligations.
    The parameter t can hold a polynomial bound computed from the input.
    The guard can include the input and the equations defining that bound. -/
structure Loop (b : List Fm) (input output : Fm) where
  t : Nat
  guard : Fm
  invariant : Fm
  bounded : invariant.bounded = true
  fresh : 1 ∉ invariant.vars
  free : output.Fresh t
  wf : output.WF
  setup : Provable b (imp input (ex t guard))
  zero : Provable b (imp guard (start invariant))
  next : Provable b (imp guard (advance invariant))
  finish : Provable b (imp guard (imp (all 0 invariant) output))

/-- The actual induction axiom used here is mechanically checked for
    boundedness and the variable side condition. -/
theorem Loop.run (s : Loop b A B) : Provable b (imp A B) := by
  let d := HProp.hilbert b Empty
  have h : Provable b s.invariant.inductionAx := by
    simpa only [embed_empty] using
      (Provable.ax (P := Empty) (b := b) (.ind s.invariant s.bounded s.fresh))
  have hs := d.under (d.chain s.zero (pair _ _)) s.next
  have he := d.under s.finish (d.chain hs h)
  exact d.chain s.setup (eliminate he (Provable.vac_of_fresh s.wf s.free))

end SIT.Internal
