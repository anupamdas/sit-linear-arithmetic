import SIT.FragNodeFallback
import SIT.FragCalcReplayBlocks

/-!
# Combining finitely many local certificates for one row

Each local derivation can see the initial prefix. Earlier certificates
survive an extension, and a skipped request does not consume any budget.
The number of requests depends only on the fixed level.
-/
namespace SIT.FragNode.Pass
open FragBuss FragTable Words
open FragModal.Replay (Emits growth growth_chain growth_ge)
open FragPositive (words)
noncomputable section

variable {m : Model} {i C : Nat} {W : List Nat} {q₀ a b : m.R.Word}

abbrev Gives (i C : Nat) (q a b : m.R.Word) (r : Request) :=
  Emits (m := m.h.toGraphModel) (positive (Nat.le_refl 1)) (labels i m) C q a (cert i b r)

theorem aggregate (hq : good i q₀)
    (emit : ∀ q, FragScan.Pref q₀ q → good i q →
      ∀ r ∈ requests i, needed i a r → Gives i C q a b r) :
    ∃ u, FragScan.Pref q₀ u ∧ good i u ∧ items i u a b (requests i) ∧
      m.M.le u.scale (growth (m := m.h.toGraphModel) (C * (requests i).length) q₀ a) := by
  let M := m.h.toGraphModel
  let hp := positive (Nat.le_refl 1)
  have aux (rs : List Request) (sub : ∀ r ∈ rs, r ∈ requests i) :
      ∃ u, FragScan.Pref q₀ u ∧ good i u ∧ items i u a b rs ∧
        m.M.le u.scale (growth (m := M) (C * rs.length) q₀ a) := by
    induction rs with
    | nil =>
      exact ⟨q₀,FragScan.Pref.refl _,hq,by simp [items],
        growth_ge (m := M) (pos := hp) _ q₀ a⟩
    | cons r rs ih =>
      obtain ⟨q,pr,g,hs,le⟩ := ih (fun t ht => sub t (List.mem_cons_of_mem _ ht))
      rw [List.length_cons,Nat.mul_succ]
      by_cases need : needed i a r
      · obtain ⟨u,e,gu,hc,c⟩ := emit q pr g r (sub r (by simp)) need
        have pre : FragModal.Replay.Pref (m := M) hp q₀ q := pr
        refine ⟨u,pre.trans e,gu,?_,growth_chain (m := M) le c⟩
        intro s he h
        rcases List.mem_cons.mp he with rfl|he
        · exact hc
        · exact hs.extend e s he h
      · refine ⟨q,pr,g,?_,growth_chain (m := M) le
          (growth_ge (m := M) (pos := hp) C q a)⟩
        intro s he h
        rcases List.mem_cons.mp he with rfl|he
        · exact (need h).elim
        · exact hs s he h
  exact aux _ (fun _ h => h)

theorem fallback_rate (hi : 1 ≤ i) (hW : 0 ∉ W) :
    ∃ E, ∀ {D : Type} {R : Ops D} (H : R.Models i) {C : Nat}, E ≤ C →
      ∀ {a q : (words H hi).R.Word}, good i q → ∀ r ∈ requests i,
        Gives i C q a ((words H hi).R.word (word (layout W).fallback)) r := by
  obtain ⟨E,h⟩ := fallback hi hW
  refine ⟨E,?_⟩
  intro D R H C le a q hq r hr
  let m := words H hi
  obtain ⟨p,hp,b⟩ := h H r hr
  apply FragModal.Replay.Emits.raise _ le
  refine FragModal.Replay.Emits.proof (m := m.h.toGraphModel) (hp := positive (Nat.le_refl 1))
    (L := labels i m) (q := q) (u := p) hq hp ?_
  exact m.R.trans b (power_mono (FragWord.Word.right_le_cat_scale m.ind a m.stream.sep) E)

end
end SIT.FragNode.Pass
