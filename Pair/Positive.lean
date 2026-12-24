import Rank.BothForms
import SIT.FragPositiveSIT
import SIT.SharpTypedDef

/-!
# Lifting a zero-level counting algorithm to the positive hierarchy

This file keeps the guarded rank computation of the MSP presentation.
All parser calls are parameters, including calls inside the two-polarity
memory scan. The only recursion in Lean is on a standard level.
-/
namespace Rank.PairScan.Positive

open SIT SIT.FragBuss SIT.Semantics SIT.Words SIT.FragTable SIT.FragScan
open SIT.FragCheck
open SIT.FragCheck.Fold (W Values)
open SIT.FragLengthGraph (lengthF)
open SIT.Sharp.Grammar (Tallies tallies)
noncomputable section

abbrev Forms := ∀ M : Model, W M → Prop

/-- The selected token census determines the grammar throughout the test. -/
def forms (U : Tallies) : Forms :=
  fun M => U.form (Sharp.World.fromPositive M)

def reference : Forms := fun M => (Fold.parser M).form

variable {U : Tallies} {i : ℕ}

theorem forms_eq (eq : U = tallies) : forms U = reference := by
  subst U
  funext M x
  exact propext (Rank.Positive.form_iff (M := M) x)

section Check
variable {M : Model} (F : Forms)

/-- The five non-atomic cases of the ordinary rank scanner. The
unguarded universal branch is excluded by the outer step test. -/
def body (i : ℕ) (lower : W M → Prop) (t u : W M) (b : Bool) (v : Values M) :=
  (t = M.R.word [.neg] → F M u ∧ v (!b) u M.stream.empty) ∧
  (t = M.R.word [.imp] → ∃ x y, u = x ⋄ y ∧ F M x ∧ F M y ∧
    v (!b) x y ∧ v b y M.stream.empty) ∧
  (t = M.R.word [.iff] → ∃ x y, u = x ⋄ y ∧ F M x ∧ F M y ∧
    v false x y ∧ v true y M.stream.empty ∧ v false y M.stream.empty ∧ v true x y) ∧
  (t = M.R.word [.all] → ∃ x a, u = x ⋄ a ∧ x.isName ∧ F M a ∧ Fold.univ i lower b v a) ∧
  (t = M.R.word [.bd] → ∃ x y a, u = (x ⋄ y) ⋄ a ∧ x.isName ∧ y.isName ∧
    F M a ∧ Fold.univ i lower b v a)

def step (i : ℕ) (lower : W M → Prop) (a : W M) (b : Bool) (v : Values M) :=
  (¬Guarded.starts a ∧ ∃ t u, a = t ⋄ u ∧ One t ∧ body F i lower t u b v) ∨
    ∃ x g d : W M, a = M.R.word [.all] ⋄ x ⋄ M.R.word [.imp] ⋄ g ⋄ d ∧
      x.isName ∧ F M g ∧ FragPresentation.Guard lengthF x g ∧ F M d ∧ v b d M.stream.empty

def operation (i : ℕ) (lower : W M → Prop) (w : W M) : Memory.Rule M :=
  fun b j v => ∃ l a r : W M, w = (l ⋄ a) ⋄ r ∧ F M a ∧ M.h.size (a ⋄ r) = j ∧
    step F i lower a b (fun c d s => v c (M.h.size (d ⋄ s ⋄ r)))

def readRoot (i : ℕ) (lower : W M → Prop) (b : Bool) (w : W M) :=
  Memory.At M (Fold.cap w) (operation F i lower w) b (M.h.size (w ⋄ M.stream.empty))

def holds (M : Model) : ℕ → Bool → W M → Prop
  | 0 => readRoot F 0 (fun _ => False)
  | j+1 => readRoot F (j+1) (holds M j false)

theorem holds_eq (M : Model) (i : ℕ) :
    holds reference M i = Guarded.holds M lengthF i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [holds,ih]
    rfl

def matrix (i : ℕ) (w : W M) :=
  F M w ∧ FragMatrixScan.WellBounds w ∧ FragMatrixScan.Absent w ∧ holds F M i true w

def tests (i : ℕ) : FragU.Checker.Exam := fun M =>
  ⟨F M,fun w => w.isName,matrix F i⟩

theorem tests_eq (i : ℕ) : tests reference i = FragU.Checker.tests lengthF i := by
  funext M
  have same : matrix reference (M := M) i = Guarded.matrix M lengthF i := by
    unfold matrix Guarded.matrix
    rw [holds_eq]
    rfl
  unfold tests FragU.Checker.tests
  rw [same]
  rfl

end Check

/-- All input words, using the original matcher and ordinary proof lines. -/
def check (U : Tallies) (i : ℕ) : FragU.Relation :=
  FragU.Checker.codes (FragU.Checker.labels (FragPresentation.extension lengthF)
    (tests (forms U) i))

theorem check_eq (eq : U = tallies) (i : ℕ) :
    check U i = FragU.Checker.check lengthF i := by
  unfold check
  rw [forms_eq eq, tests_eq]
  rfl

section Direct
open FragU
variable {Γ : Ctx} {w a : WFn Γ} {F lower : Forms} {v : VFn Γ}

/-- Lift just the word argument to a context on all sharp worlds. Its
two coordinates are evaluated from the same two terms as in the
positive-model context. No agreement or uniqueness of tallies enters
the construction of the bounded formula. -/
theorem forms_def (U : Tallies) : Defines (forms U) := by
  intro Γ w hw
  obtain ⟨s,hs,es⟩ := hw.scale
  obtain ⟨r,hr,er⟩ := hw.raw
  let Δ : Sharp.Uniform.Ctx :=
    { X := fun m => m.R.Word
      next := Γ.next
      sat := fun m σ x => m.O.eval σ s = x.scale ∧ m.O.eval σ r = x.raw
      stable := by
        intro m σ x h i hi v
        rw [m.O.eval_set σ i v s (hs i hi),m.O.eval_set σ i v r (hr i hi)]
        exact h }
  have hx : Sharp.Uniform.WNum Δ (fun _ x => x) :=
    ⟨⟨s,hs,fun _ _ _ h => h.1⟩,⟨r,hr,fun _ _ _ h => h.2⟩⟩
  obtain ⟨f,b,h⟩ := U.form_def hx
  exact ⟨f,b,fun m σ x p => h (Sharp.World.fromPositive m) σ (w m x)
    ⟨es m σ x p,er m σ x p⟩⟩

private theorem rule_def (d : Defines F) (i : ℕ) (hl : Defines lower)
    (ha : WNum Γ a) (hv : CanEval Γ v) (b : Bool) :
    Pred Γ (fun m x => ∃ t u, a m x = t ⋄ u ∧ One t ∧ body F i (lower m) t u b (v m x)) := by
  apply ha.cut
  intro Δ r e t u ht hu
  have tag (c : Tok) := ht.eq (WNum.word Δ [c])
  refine (ht.scale.eq (Num.emb Δ 16)).and ?_
  unfold body
  refine ((tag .neg).imp ((d hu).and (hv e hu (WNum.empty _) (!b)))).and ?_
  refine ((tag .imp).imp ?_).and ?_
  · apply hu.cut
    intro Θ s f x y hx hy
    exact (d hx).and ((d hy).and
      ((hv (e.comp f) hx hy (!b)).and (hv (e.comp f) hy (WNum.empty _) b)))
  refine ((tag .iff).imp ?_).and ?_
  · apply hu.cut
    intro Θ s f x y hx hy
    exact (d hx).and ((d hy).and
      ((hv (e.comp f) hx hy false).and ((hv (e.comp f) hy (WNum.empty _) true).and
        ((hv (e.comp f) hy (WNum.empty _) false).and (hv (e.comp f) hx hy true)))))
  refine Pred.and ((tag .all).imp ?_) ((tag .bd).imp ?_)
  · apply hu.cut
    intro Θ s f x y hx hy
    exact hx.isName.and ((d hy).and
      (univ_def i hl hy (v := fun m z => v m (r m (s m z))) (fun g => hv ((e.comp f).comp g)) b))
  · apply hu.subword
    intro Θ s f x y a hx hy ha
    exact hx.isName.and (hy.isName.and ((d ha).and
      (univ_def i hl ha (v := fun m z => v m (r m (s m z))) (fun g => hv ((e.comp f).comp g)) b)))

private theorem tail_def (c : Tok) (ha : WNum Γ a)
    {P : ∀ m, Γ.X m → W m → Prop}
    (hp : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {u : WFn Δ},
      WNum Δ u → Pred Δ (fun m x => P m (r m x) (u m x))) :
    Pred Γ (fun m x => ∃ u, a m x = m.R.word [c] ⋄ u ∧ P m x u) := by
  refine (ha.cut (F := fun m x t u => t = m.R.word [c] ∧ P m x u)
    (fun {_ _} e {_ _} ht hu => (ht.eq (WNum.word _ [c])).and (hp e hu))).congr ?_
  intro m x
  exact ⟨fun ⟨_,u,h,rfl,p⟩ => ⟨u,h,p⟩,fun ⟨u,h,p⟩ => ⟨_,u,h,rfl,p⟩⟩

private theorem step_def (d : Defines F) (i : ℕ) (hl : Defines lower)
    (ha : WNum Γ a) (hv : CanEval Γ v) (b : Bool) :
    Pred Γ (fun m x => step F i (lower m) (a m x) b (v m x)) := by
  refine (ha.starts.neg.and (rule_def d i hl ha hv b)).or ?_
  let Q (m : Model) (y : Γ.X m) (x g z : W m) := x.isName ∧ F m g ∧
    FragPresentation.Guard lengthF x g ∧ F m z ∧ v m y b z m.stream.empty
  refine (tail_def .all ha (P := fun m y u => ∃ x z, u = x ⋄ z ∧ ∃ s,
    z = m.R.word [.imp] ⋄ s ∧ ∃ g a, s = g ⋄ a ∧ Q m y x g a) ?_).congr ?_
  · intro Δ r e u hu
    apply hu.cut
    intro Θ s f x z hx hz
    apply tail_def .imp hz
    intro Υ t l w hw
    apply hw.cut
    intro Ξ q k g a hg ha
    have p := hx.lift (l.comp k)
    exact p.isName.and ((d hg).and ((p.guard lengthF hg).and
      ((d ha).and (hv (e.comp (f.comp (l.comp k))) ha (WNum.empty _) b))))
  intro m y
  constructor
  · rintro ⟨_,h,x,_,rfl,_,rfl,g,z,rfl,r⟩
    exact ⟨x,g,z,h,r⟩
  · rintro ⟨x,g,z,h,r⟩
    exact ⟨_,h,x,_,rfl,_,rfl,g,z,rfl,r⟩

private theorem operation_def (d : Defines F) (i : ℕ) (hl : Defines lower) (hw : WNum Γ w) :
    CanRead Γ (fun m x => operation F i (lower m) (w m x)) := by
  intro Δ r e j p n hj hp hn b
  apply (hw.lift e).subword (G := fun m x _ a u =>
    F m a ∧ m.h.size (a ⋄ u) = j m x ∧
      step F i (lower m) a b (fun c z s => Memory.read m (p m x) (n m x) c (m.h.size (z ⋄ s ⋄ u))))
  intro Θ s f l a u _ ha hu
  refine (d ha).and (((ha.cat hu).size.eq (hj.lift f)).and ?_)
  refine step_def d i hl ha (v := fun m x c z v =>
    Memory.read m (p m (s m x)) (n m (s m x)) c (m.h.size (z ⋄ v ⋄ u m x))) ?_ b
  intro Υ z g a v ha hv c
  have h := (ha.cat (hv.cat (hu.lift g))).size
  cases c
  · exact (hn.lift (f.comp g)).bit h
  · exact (hp.lift (f.comp g)).bit h

private theorem readRoot_def (d : Defines F) (i : ℕ) (hl : Defines lower) (hw : WNum Γ w)
    (b : Bool) : Pred Γ (fun m x => readRoot F i (lower m) b (w m x)) :=
  at_def (F := fun m x => operation F i (lower m) (w m x)) (operation_def d i hl hw)
    (hw.code.add hw.code).succ (hw.cat (WNum.empty Γ)).size b

theorem holds_def (d : Defines F) (i : ℕ) (b : Bool) :
    Defines (fun m => holds F m i b) := by
  induction i generalizing b with
  | zero =>
    have h : Defines (fun _ _ => False) := by
      intro Δ a ha
      exact (ha.eq ha).neg.congr (fun _ _ => by simp)
    exact fun {_ _} hw => readRoot_def d 0 (lower := fun _ _ => False) h hw b
  | succ i ih =>
    exact fun {_ _} hw => readRoot_def d (i+1) (lower := fun m => holds F m i false)
      (ih false) hw b

theorem tests_def (d : Defines F) (i : ℕ) : Checker.Tests (tests F i) :=
  ⟨fun hw => d hw,fun hw => hw.isName,fun hw =>
    (d hw).and (hw.wellBounds.and (hw.absent.and (holds_def d i true hw)))⟩

theorem check_def (U : Tallies) (i : ℕ) {p a : Fn Γ} (hp : Num Γ p) (ha : Num Γ a) :
    Pred Γ (fun m x => check U i m (p m x) (a m x)) :=
  ((tests_def (forms_def U) i).labels_def (FragPresentation.extension lengthF)).codes hp ha

/-- Uniform bounded checker compiled directly from the selected parser.
This result has no semantic comparison hypothesis. -/
theorem representsDirect (U : Tallies) (i : ℕ) :
    Nonempty (FragU.Representation (check U i)) :=
  FragU.representable _ (check_def U i FragU.firstInput FragU.secondInput)

end Direct

theorem represents (eq : U = tallies) (i : ℕ) :
    Nonempty (FragU.Representation (check U i)) := by
  apply FragU.representable
  rw [check_eq eq]
  exact FragU.Checker.proof lengthF i FragU.firstInput FragU.secondInput

theorem reads {t : Graph.Test} (eq : U = tallies) (hi : 1 ≤ i)
    (ht : FragU.Exact (check U i) t.check) :
    FragPresentation.Modal.Reads FragU.cleanLength hi t := by
  rw [check_eq eq] at ht
  intro D R K l σ
  exact (ht (FragCheck.Concrete.model K hi) σ).trans
    (FragU.Checker.check_eq K hi FragU.cleanLength l _ _)

section Transfer
open FragModal FragModal.Replay FragNode FragNode.Pass FragNode.Names FragPositive.Binary
open FragCheck.GuardBridge (base schema)
open FragPositive (T equivalent length_meaning)
open FragPositive.Replay (first_pass)
open SIT.Form (imp)

variable {t : Graph.Test} (hi : 1 ≤ i) (cert : FragPresentation.Modal.Reads FragU.cleanLength hi t)
include cert

theorem compare_boxes (A : Fm) :
    (T i).Proves (imp (FragPositive.box i A) (Sharp.box t A)) := by
  refine (equivalent hi (A := imp (FragPositive.box i A) (Sharp.box t A)) ⟨((Fixed.withChecker (FragPositive.checker i)).wellFormed.box A).1,
    ((Fixed.withChecker t).wellFormed.box _).1⟩).mpr ?_
  intro D R h σ
  have l := length_meaning h hi
  exact fun v => ((cert h l).boxed σ A).mpr ((FragPositive.reads hi h l).boxed σ A |>.mp v)

/-- The replay construction is the original one up to the last fixed
implication. Its conclusion uses exactly the formula of this checker. -/
theorem polynomial (A : Fm) :
    ∃ d, (T i).Proves (UniformB.replaySentence t A d) := by
  obtain ⟨xs,x⟩ := FragPositive.Replay.nodes (FragPositive.quantified hi) A
  obtain ⟨ys,y⟩ := FragPositive.Replay.axioms (FragPositive.Replay.frames hi)
  obtain ⟨zs,z⟩ := FragPositive.Binary.library hi
  obtain ⟨us,u⟩ := Names.table_blocks hi
  let W := (xs ++ ys ++ zs ++ us).filter (· != 0)
  have hw : 0 ∉ W := by simp [W]
  obtain ⟨C,nodes⟩ := x W hw (fun j h ne => by simp [W,h,ne])
  obtain ⟨B,ax⟩ := y W hw (fun j h ne => by simp [W,h,ne])
  have lib := z W hw (fun j h ne => by simp [W,h,ne])
  obtain ⟨_,_,_,_,_,names,_⟩ := u W hw (fun j h ne => by simp [W,h,ne])
  obtain ⟨k,build⟩ := first_pass hw nodes
  obtain ⟨J,steps⟩ := FragPositive.Binary.ready hi lib names B k (radius A) A
    (by unfold radius Marking.depth; omega)
  have tail := (basis (T i)).chain
    (last_imp FragU.cleanLength hi hw (FragPositive.checker i) A) (compare_boxes hi cert A)
  obtain ⟨d,run⟩ := fixed_poly (hp hi) A tail k J
  refine ⟨d,(equivalent hi (UniformB.replaySentence_wf _ A d)).mpr ?_⟩
  intro D R H σ
  apply (sat_replay t H.ring A d σ).mpr
  intro n pr
  have reader := cert H (length_meaning H hi)
  obtain ⟨p,rfl,src⟩ := (reader.cert n A).mp pr
  obtain ⟨t,s,full,inv,le⟩ := build H src
  have ready := steps H src full inv le (ax H (A := A) full inv)
  have cl := FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi)
  obtain ⟨q,bq,hq⟩ := run H hi (base H FragU.cleanLength (length_meaning H hi))
    (schema H FragU.cleanLength (length_meaning H hi)) (cl.toCorrect.labels (hp hi)) src ready
  exact ⟨q.code,bq,(reader.cert q.code _).mpr ⟨q,rfl,hq⟩⟩

theorem positive_d3 (A : Fm) :
    (T i).Proves (imp (Sharp.box t A) (Sharp.box t (Sharp.box t A))) := by
  obtain ⟨_,p⟩ := polynomial hi cert A
  refine (equivalent hi (A := imp (Sharp.box t A) (Sharp.box t (Sharp.box t A))) ⟨((Fixed.withChecker t).wellFormed.box _).1,((Fixed.withChecker t).wellFormed.box _).1⟩).mpr ?_
  intro D R H
  have L := length_meaning H hi
  exact (cert H L).d3 (FragCalc.sound (base H FragU.cleanLength L)
    (schema H FragU.cleanLength L) p)

theorem positive_sit : (T i).Proves (SITFormula t) :=
  sit_of_laws _ t (fun p => FragPresentation.Modal.d1 cert p)
    (FragPresentation.Modal.d2 cert) (positive_d3 hi cert _)


end Transfer

/-- Transfer to any representation meeting the structural all-model
specification, including every nested call of the replacement parser. -/
theorem invariant {t : Graph.Test} (eq : U = tallies) (hi : 1 ≤ i)
    (ht : FragU.Exact (check U i) t.check) :
    (∀ A, ∃ d, (FragPositive.T i).Proves (UniformB.replaySentence t A d)) ∧
    (∀ A, (FragPositive.T i).Proves (Form.imp (Sharp.box t A) (Sharp.box t (Sharp.box t A)))) ∧
    (FragPositive.T i).Proves (SITFormula t) :=
  ⟨polynomial hi (reads eq hi ht),positive_d3 hi (reads eq hi ht),
    positive_sit hi (reads eq hi ht)⟩

end
end Rank.PairScan.Positive
