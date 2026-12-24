import SIT.FragNodeBasicProof
import SIT.FragNodeExact
import SIT.FragModalMatches
import SIT.FragModalBinaryPrint
import SIT.FragCalcReplayBlocks

/-!
# Finite arithmetic axiom emission in arbitrary positive models

Each base axiom is inspected to its full height in the very same table
as the conclusion. The finite maximum of the standard proofs is taken
before the model, source proof, checked table and output prefix are chosen.
-/
namespace SIT.FragPositive.Binary
open Semantics FragBuss FragModal FragModal.Replay FragNode FragNode.Names
open FragLengthGraph FragPresentation Words
noncomputable section
variable {W : List Nat} {A B : Fm} {i K : Nat} {hi : 1 ≤ i}
  {D : Type} {R : Ops D} {H : R.Models i} {n : D} {p t q a : H.ring.Word}

/-- Literal printing commutes with the fixed star context. -/
theorem lifted_standard {T : Theory} {m : Model T} (pos : T.Positive) (i : Nat) (E : Fm) :
    lifted (m := m) pos i (m.R.word (word E)) =
      m.R.word (word (UniformB.star (checker i) E)) := by
  unfold lifted
  rw [liftPattern,Model.print,Model.print,Model.print,Model.print_embed]
  simp only [UniformB.star,word]
  change _ = m.R.word ([.all] ++ (varWord 0 ++ ([.imp] ++ word E ++ word (UniformB.provAt (checker i)))))
  simp only [List.append_assoc,FragWord.word_append m.R (m.weak pos)]
  rfl

def BasicRate (hi : 1 ≤ i) (W : List Nat) (K : Nat) (B : Fm) :=
  ∀ {D : Type} {R : Ops D} (H : R.Models i) {q : H.ring.Word},
    Good (m := bundle H hi) (hp hi) (table H hi) q →
    Emits (m := bundle H hi) (hp hi) (table H hi) K q (H.ring.word (word B))
      (H.ring.word (word (UniformB.star (checker i) (desc W B))))

theorem basic_single (hi : 1 ≤ i) (hw : 0 ∉ W) (hb : B ∈ extension lengthF) :
    ∃ K, BasicRate hi W K B := by
  obtain ⟨K,h⟩ := fixed_emit hi (basic_provable hi hw hb)
  exact ⟨K,fun {_ _} H {_} ok => h H ok⟩

private theorem basic_family (hi : 1 ≤ i) (hw : 0 ∉ W) (bs : List Fm)
    (sub : ∀ B ∈ bs, B ∈ extension lengthF) :
    ∃ K, ∀ B ∈ bs, BasicRate hi W K B := by
  induction bs with
  | nil => exact ⟨0,by simp⟩
  | cons b bs ih =>
    obtain ⟨k,hk⟩ := basic_single hi hw (sub b (by simp))
    obtain ⟨j,hj⟩ := ih (fun B hb => sub _ (List.mem_cons_of_mem _ hb))
    refine ⟨max k j,?_⟩
    intro B hb D R H q hq
    rcases List.mem_cons.mp hb with rfl|hb
    · exact (hk H hq).raise (Nat.le_max_left _ _)
    · exact (hj B hb H hq).raise (Nat.le_max_right _ _)

theorem basic_rate (hi : 1 ≤ i) (hw : 0 ∉ W) :
    ∃ K, ∀ B ∈ extension lengthF, BasicRate hi W K B :=
  basic_family hi hw _ (fun _ hb => hb)

theorem basic_emit (rates : ∀ B ∈ extension lengthF, BasicRate hi W K B)
    (h : Pass.Full W (Marking.depth (extension lengthF) A) (m := words H hi) n p t)
    (ha : (stream H hi).member p a) (hb : ∃ B ∈ extension lengthF, a = H.ring.word (word B))
    (hq : Good (m := bundle H hi) (hp hi) (table H hi) q) :
    Emits (m := bundle H hi) (hp hi) (table H hi) K q a
      (read H hi t a) := by
  obtain ⟨B,base,rfl⟩ := hb
  have l := Pass.literal_base (m := words H hi) (W := W) (A := A) h.1 h.2 base ha
  have v : value (words H hi).stream t (H.ring.word (word B)) =
      H.ring.word (word (desc W B)) := value_of_lookup (words H hi).stream h.1.2.1 l
  rw [read,v]
  exact (congrArg (Emits (m := bundle H hi) (hp hi) (table H hi) K q (H.ring.word (word B)))
    (lifted_standard (m := bundle H hi) (hp hi) i (desc W B))).mpr (rates B base H hq)

theorem basic_emission (hi : 1 ≤ i) (hw : 0 ∉ W) :
    ∃ K, ∀ {D : Type} {R : Ops D} (H : R.Models i) {A : Fm} {n : D}
      {p t a q : H.ring.Word},
      Pass.Full W (Marking.depth (extension lengthF) A) (m := words H hi) n p t →
      (stream H hi).member p a → (∃ B ∈ extension lengthF, a = H.ring.word (word B)) →
      Good (m := bundle H hi) (hp hi) (table H hi) q →
      Emits (m := bundle H hi) (hp hi) (table H hi) K q a
        (read H hi t a) := by
  obtain ⟨K,h⟩ := basic_rate hi hw
  refine ⟨K,?_⟩
  intro X S H' A n p t a q full ha hb hq
  exact basic_emit (H := H') (A := A) h full ha hb hq

end
end SIT.FragPositive.Binary
