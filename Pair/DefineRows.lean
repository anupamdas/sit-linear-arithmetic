import Pair.DefineBits

/-! Literal bounded formulas for the local adder and row answer tests. -/

namespace Rank.PairScan.Define
open SIT SIT.Sharp.Uniform Rank.Engine
noncomputable section
open Classical
variable {Γ : Ctx} {n i j u v r s z w : Fn Γ} {P Q R S T : Rel Γ}

/-- Eliminate a unit bit by its two possible values, with no numerical choice. -/
theorem useBit (hp : Pred Γ P) {F : ∀ m, Γ.X m → m.D → Prop}
    (d : ∀ {w : Fn Γ}, Num Γ w → Pred Γ (fun m a => F m a (w m a))) :
    Pred Γ (fun m a => F m a (unitBit (ofSharp m) (P m a))) := by
  apply ((hp.and (d (Num.one Γ))).or (hp.neg.and (d (Num.zero Γ)))).congr
  intro m a
  by_cases h : P m a <;> simp only [unitBit,h,if_true,if_false,not_true_eq_false,not_false_eq_true,
    true_and,false_and,or_false,false_or] <;> rfl

private def adder (m : Engine) (a b c d e : m.X) := 2*a + b = c + d + e
private def endRow (m : Engine) (r s p q : m.X) := r = 2*s + p + q

theorem digit (hp : Pred Γ P) (hq : Pred Γ Q) (hr : Pred Γ R) (hs : Pred Γ S) (ht : Pred Γ T) :
    Pred Γ (fun m a =>
      2 * unitBit (ofSharp m) (P m a) + unitBit (ofSharp m) (Q m a) =
      unitBit (ofSharp m) (R m a) + unitBit (ofSharp m) (S m a) + unitBit (ofSharp m) (T m a)) := by
  apply useBit hp (F := fun m x p => adder (ofSharp m) p (unitBit _ (Q m x))
    (unitBit _ (R m x)) (unitBit _ (S m x)) (unitBit _ (T m x)))
  intro a ha
  apply useBit hq (F := fun m x q => adder (ofSharp m) (a m x) q
    (unitBit _ (R m x)) (unitBit _ (S m x)) (unitBit _ (T m x)))
  intro b hb
  apply useBit hr (F := fun m x r => adder (ofSharp m) (a m x) (b m x) r
    (unitBit _ (S m x)) (unitBit _ (T m x)))
  intro c hc
  apply useBit hs (F := fun m x s => adder (ofSharp m) (a m x) (b m x) (c m x) s
    (unitBit _ (T m x)))
  intro d hd
  apply useBit ht (F := fun m x t => adder (ofSharp m) (a m x) (b m x) (c m x) (d m x) t)
  intro e he
  exact ((double ha).add hb).eq ((hc.add hd).add he)

theorem finalDigit (hr : Num Γ r) (hs : Num Γ s) (hp : Pred Γ P) (hq : Pred Γ Q) :
    Pred Γ (fun m x => endRow (ofSharp m) (r m x) (s m x)
      (unitBit _ (P m x)) (unitBit _ (Q m x))) := by
  apply useBit hp (F := fun m x p => endRow (ofSharp m) (r m x) (s m x) p (unitBit _ (Q m x)))
  intro a ha
  apply useBit hq (F := fun m x q => endRow (ofSharp m) (r m x) (s m x) (a m x) q)
  intro b hb
  exact hr.eq (((double hs).add ha).add hb)

theorem tape (ts : List Words.Tok) (hn : Num Γ n) (hu : Num Γ u) (hw : Num Γ w) :
    Pred Γ (fun m a => Tape (m := ofSharp m) (n m a) (Sharp.Letters ts m (w m a)) (u m a)) := by
  have b : Pred Γ (fun m a => ∀ j : (ofSharp m).X, j < n m a →
      (hi (m := ofSharp m) (n m a) (u m a) 0 j ↔ Sharp.Letters ts m (w m a) j)) := by
    apply eachLt hn
    intro Δ s e j hj
    exact (high (hn.lift e) (hu.lift e) (Num.zero _) hj).iff
      ((Sharp.letters_test ts).uniform (hw.lift e) hj)
  have c : Pred Γ (fun m a => ∀ i : (ofSharp m).X, i < m.O.len (n m a) →
      ∀ j, j < width (m := ofSharp m) (n m a) (i+1) →
      2*unitBit (ofSharp m) (hi (m := ofSharp m) (n m a) (u m a) (i+1) j) +
      unitBit (ofSharp m) (carry (m := ofSharp m) (n m a) (u m a) (i+1) (j+1)) =
      unitBit (ofSharp m) (hi (m := ofSharp m) (n m a) (u m a) i (2*j)) +
      unitBit (ofSharp m) (hi (m := ofSharp m) (n m a) (u m a) i (2*j+1)) +
      unitBit (ofSharp m) (carry (m := ofSharp m) (n m a) (u m a) (i+1) j)) := by
    apply eachLt hn.len
    intro Δ s e i hI
    apply eachLt ((hn.lift e).msp hI.succ)
    intro Θ t f j hj
    have N := hn.lift (e.comp f)
    have U := hu.lift (e.comp f)
    have I := hI.lift f
    exact digit (high N U I.succ hj) (low N U I.succ hj.succ)
      (high N U I (double hj)) (high N U I (double hj).succ) (low N U I.succ hj)
  exact ((hu.len.le ((four Γ).mul hn)).and (b.and c)).congr fun m x =>
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.size,h.first,h.step⟩⟩

theorem answer (hn : Num Γ n) (hu : Num Γ u) (hv : Num Γ v) (hz : Num Γ z) :
    Pred Γ (fun m a => Answer (m := ofSharp m) (n m a) (u m a) (v m a) (z m a)) := by
  unfold Answer
  apply (hv.len.le (double hn)).and
  apply (unary hn hv (Num.zero Γ) hz).and
  apply (unary hn hv hn.len (Num.zero Γ)).and
  apply eachLt hn.len
  intro Δ b e i hI
  apply (hn.lift e).bind
  intro Θ c f r hr
  apply (hn.lift (e.comp f)).bind
  intro Ξ d g s hs
  have l := (e.comp f).comp g
  have N := hn.lift l
  have U := hu.lift l
  have V := hv.lift l
  have I := hI.lift (f.comp g)
  have R := hr.lift g
  exact (unary N V I R).and ((unary N V I.succ hs).and
    (finalDigit R hs (low N U I.succ (N.msp I.succ)) (odd N U I)))

end
end Rank.PairScan.Define
