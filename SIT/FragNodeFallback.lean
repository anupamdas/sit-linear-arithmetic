import SIT.FragNodePass
import SIT.FragNodeLayout

/-!
# A fixed proof of each certificate for the replacement equation

The default is an atom. Both signs of its rank pass at every level,
and the literal word satisfies every induction side condition. Finiteness
of the request list permits a uniform exponent independent of the input.
-/
namespace SIT.FragNode.Pass
open Form Semantics Words FragBuss FragTable FragScan FragMatrixScan FragCheck
open FragLengthGraph FragPresentation
open FragPositive (words)
open FragModal.Model (print_embed)
open FragName.Templates (atArg)
noncomputable section

variable {i : Nat} {W : List Nat} {m : Model}

def criterion (i : Nat) : Request → Test
  | .form => Grammar.tallies.form
  | .well => fun _ => WellBounds
  | .absent => fun _ => Absent
  | .sign k b => fun m => Guarded.holds m lengthF k b
  | .matrix => fun m => Guarded.matrix m lengthF i

def classifier (i : Nat) : (r : Request) → Graph [0] (coded (criterion i r))
  | .form => isForm
  | .well => isWellBound
  | .absent => isAbsent
  | .sign k b => isRank lengthF k b
  | .matrix => isMatrix lengthF i

theorem classifies (i : Nat) (r : Request) : test i r = (classifier i r).body := by
  cases r <;> rfl

theorem fallback_flags (m : Model) (i : Nat) (r : Request) :
    criterion i r m (m.R.word (word (Form.eq 0 0))) := by
  have f := FragScan.Grammar.tallies.form_word (m := m) (Form.eq 0 0)
  have w := (well_bounds_standard m (Form.eq 0 0)).mpr trivial
  have a := (Reads.formula m (Form.eq 0 0)).absent.mpr (by decide)
  have s := Guarded.atom (.eq 0 0) (m := m) f lengthF
  cases r with
  | form => exact f
  | well => exact w
  | absent => exact a
  | sign k b => exact s k b
  | matrix => exact ⟨f,w,a,s i true⟩

def fallbackCert (W : List Nat) (i : Nat) (r : Request) : Fm :=
  NodeCert.cert (test i r) (atArg (layout W).fallback)

theorem fallback_proof (hi : 1 ≤ i) (hW : 0 ∉ W) (r : Request) :
    (FragPositive.T i).Proves (fallbackCert W i r) := by
  have hd : Describes (layout W).fallback (word (Form.eq 0 0)) := desc_word hW _
  unfold fallbackCert
  rw [classifies]
  refine (FragPositive.equivalent hi (NodeCert.cert_wf (classifier i r).wf ?_)).mpr ?_
  · intro j
    unfold atArg Logic.atVar
    split
    · exact hd.1
    · exact ⟨trivial,hd.1⟩
  intro D R H σ
  let m := words H hi
  let U : Empty → m.D → Prop := fun j => nomatch j
  apply (Aux.sat_embed m.M U σ _).mp
  rw [embed_empty]
  have he (τ : Val m.D) (j : Nat) :
      Aux.sat m.M U τ (atArg (layout W).fallback j) ↔
        τ j = (m.R.word (word (Form.eq 0 0))).code := by
    rw [← embed_empty (atArg (layout W).fallback j), Aux.sat_embed]
    by_cases h : j = 0
    · subst j; exact hd.2 m τ
    · exact hd.arg m τ h
  exact (sat_cert (m := m) U σ (classifier i r)
    (p := fun x => x = (m.R.word (word (Form.eq 0 0))).code) he).mpr
      ⟨⟨_,rfl⟩,fun _ h => ⟨⟨_,h.symm,fallback_flags m i r⟩,fun _ g => h.trans g.symm⟩⟩

theorem fallback_word (m : Model) (W : List Nat) (i : Nat) (r : Request) :
    m.R.word (word (fallbackCert W i r)) =
      cert i (m.R.word (word (layout W).fallback)) r := by
  let f : Empty → m.R.Word := fun j => nomatch j
  let hp := positive (Nat.le_refl 1)
  refine (print_embed (m := m.h.toGraphModel) hp f (fallbackCert W i r)).symm.trans ?_
  rw [embed_empty]
  unfold fallbackCert atArg
  rw [← embed_empty (layout W).fallback,line_print,print_embed,embed_empty]
  rfl

private def ProofBound (i : Nat) (hi : 1 ≤ i) (W : List Nat) (C : Nat) (r : Request) :=
  ∀ {D : Type} {R : Ops D} (H : R.Models i),
    ∃ p, (words H hi).stream.accept (labels i (words H hi)) p
        (cert i ((words H hi).R.word (word (layout W).fallback)) r) ∧
      (words H hi).M.le p.scale (power (words H hi) ((words H hi).R.emb 16) C)

private theorem single (hi : 1 ≤ i) (hW : 0 ∉ W) (r : Request) :
    ∃ C, ProofBound i hi W C r := by
  obtain ⟨C,h⟩ := FragName.Templates.Proof.fixed (hp := pos length_wf hi) (fallback_proof hi hW r)
  refine ⟨C,?_⟩
  intro D R H
  have g := GuardBridge.closed H hi FragU.cleanLength (FragPositive.length_meaning H hi)
  obtain ⟨p,le,gp⟩ := h _ _ g
  refine ⟨p,?_,le⟩
  rw [← fallback_word]
  unfold labels
  rw [FragU.Checker.labels_eq H hi FragU.cleanLength (FragPositive.length_meaning H hi)]
  exact gp

private theorem ProofBound.raise {hi : 1 ≤ i} {r : Request} {C E : Nat}
    (h : ProofBound i hi W C r) (le : C ≤ E) : ProofBound i hi W E r := by
  intro D R H
  obtain ⟨p,hp,lb⟩ := h H
  refine ⟨p,hp,(words H hi).R.trans lb ?_⟩
  let m := words H hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [power_add]
  have g := m.R.mul_le_mul_left (power m (m.R.emb 16) C)
    (power_ge_one (m := m) (word_one m.stream.sep) k)
  rwa [m.R.mul_one] at g

theorem fallback (hi : 1 ≤ i) (hW : 0 ∉ W) :
    ∃ C : Nat, ∀ {D : Type} {R : Ops D} (H : R.Models i) (r : Request), r ∈ requests i →
      ∃ p, (words H hi).stream.accept (labels i (words H hi)) p
          (cert i ((words H hi).R.word (word (layout W).fallback)) r) ∧
        (words H hi).M.le p.scale (power (words H hi) ((words H hi).R.emb 16) C) := by
  have aux (rs : List Request) : ∃ C, ∀ r ∈ rs, ProofBound i hi W C r := by
    induction rs with
    | nil => exact ⟨0,by simp⟩
    | cons t ts ih =>
      obtain ⟨C,h⟩ := ih
      obtain ⟨E,g⟩ := single hi hW t
      refine ⟨C+E,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact g.raise (Nat.le_add_left _ _)
      · exact ProofBound.raise (h r hr) (Nat.le_add_right _ _)
  obtain ⟨C,h⟩ := aux (requests i)
  exact ⟨C,fun H r hr => h r hr H⟩

end
end SIT.FragNode.Pass
