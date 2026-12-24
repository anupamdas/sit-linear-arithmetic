import SIT.FragModalReplayResult

/-!
# Discharging the terminal template with a fixed literal proof

The same standard derivation is printed in all models. Its token count
contributes to the polynomial exponent before the model and original proof
are supplied. Only the image of the final formula has to be fixed.
-/
namespace SIT.FragModal.Replay
open FragBuss Semantics FragDef Words Form

variable {T : Theory} {A U B : Fm}

/-- Take the printed length from a derivation of the terminal implication. -/
theorem fixed_tail (pos : T.Positive) (proof : T.Proves (imp U B)) :
    ∃ j : Nat, ∀ (m : Model T) (L : Lines.Labels m.R.Word), Anchors m.R T L →
      ∀ p a : m.R.Word, (m.stream pos).accept L p a →
      ∃ w : m.R.Word, (m.stream pos).accept L w
        (arrow pos L (m.R.word (word U)) (m.R.word (word B))) ∧
        m.M.le w.scale (power m.R p.scale j) := by
  obtain ⟨r,d⟩ := proof
  let ts := proofWord (r ++ [imp U B])
  refine ⟨ts.length,?_⟩
  intro m L anchors p a hp
  refine ⟨m.R.word ts,?_,?_⟩
  · have e := word_imp m.R (m.weak pos) anchors U B
    change _ = arrow pos L _ _ at e
    rw [← e]
    exact ⟨good_of_derivation m.R (m.weak pos) anchors d,
      FragWord.word_clean m.R (m.weak pos) _,m.R.word (proofWord r),
      FragWord.proof_break m.R (m.weak pos) r,word_snoc m.R (m.weak pos) r _⟩
  obtain ⟨_,_,e⟩ := hp.2.2
  apply Model.lit_bound
  rw [e]
  exact FragWord.Word.right_le_cat_scale (m.weak pos) _ (m.stream pos).sep

variable {k C : Nat}

/-- Local data remaining after the first pass. There is no assumption
of a second pass, nor any induction assumption in this interface. -/
def Ready {D : Type} {R : Ops D} {i : Nat} (H : R.Models i)
    (base : R.graphs.Models T.axioms) (schema : FragCalc.Induction T.allowed R.graphs)
    (pos : T.Positive) (L : Lines.Labels H.ring.Word) (A U : Fm) (k C : Nat)
    (p : H.ring.Word) :=
  let m := Model.ofBuss (T := T) H base schema
  ∃ (Γ : Ctx D) (σ : Val D) (x : Γ.X) (f : H.ring.Word → H.ring.Word) (s : H.ring.Word),
    Γ.sat σ x ∧ LabelSig H Γ L ∧ LiftSig H Γ f ∧
    Templates (m := m) pos L f C p s ∧ Good (m := m) pos L s ∧
    R.le s.scale (power H.ring p.scale k) ∧ f (H.ring.word (word A)) = H.ring.word (word U)

theorem fixed_poly (pos : T.Positive) (A : Fm) (proof : T.Proves (imp U B)) (k C : Nat) :
    ∃ d : Nat, ∀ {D : Type} {R : Ops D} {i : Nat} (H : R.Models i) (hi : 1 ≤ i)
      (base : R.graphs.Models T.axioms) (schema : FragCalc.Induction T.allowed R.graphs)
      {L : Lines.Labels H.ring.Word}, Anchors H.ring T L →
      ∀ {p : H.ring.Word}, (stream H hi).accept L p (H.ring.word (word A)) →
      Ready H base schema pos L A U k C p → ∃ q : H.ring.Word,
        R.le q.code (power H.ring (H.ring.addFn p.code (H.ring.emb 2)) d) ∧
        (stream H hi).accept L q (H.ring.word (word B)) := by
  obtain ⟨j,tail⟩ := fixed_tail pos proof
  refine ⟨exponent k C j,?_⟩
  intro D R i H hi base schema L anchors p source ready
  let m := Model.ofBuss (T := T) H base schema
  obtain ⟨Γ,σ,x,f,s,hx,hl,hf,lib,init,bs,e⟩ := ready
  obtain ⟨w,hw,bw⟩ := tail m L anchors p (H.ring.word (word A)) source
  apply poly hi hl hf hx lib source init bs (w := w) (j := j) _ bw
    ((anchors.form (H.ring.word_code _)).mpr ⟨B,rfl⟩) (FragWord.word_clean H.ring (H.ind.weak hi) _)
  rw [e]
  exact hw

end SIT.FragModal.Replay
