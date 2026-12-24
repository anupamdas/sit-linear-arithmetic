import SIT.FragGBindProof
import SIT.FragCheckBinaryStable

/-!
# A finite ordinary Hilbert library for all nine guarded binders

The covering variables are chosen from fixed proofs before the prefix.
Both the request set and the tree set are standard finite lists.
-/
namespace SIT.FragNode.GBind
open Form FragBuss FragPositive Pass FragModal
open FragCalc.Stable (Rate)
open Patterns (chain)
noncomputable section
variable {i : Nat} {r : Request} {t : Tree} {act : ActiveTest}

private theorem fresh_embed {a : Fm} {j : Nat} (h : a.Fresh j) : (a.embed : F).Fresh j := by
  unfold embed
  induction a with
  | hole i => cases i
  | all _ _ ih => exact Or.imp_right ih h
  | bd _ _ _ ih => exact ⟨h.1,Or.imp_right ih h.2⟩
  | _ => simp_all [subst,Fresh]

theorem raw_fresh {k : Nat} (hk : k ≠ 0) : raw.Fresh k := by
  by_cases h : k = 2
  · exact Or.inl h
  by_cases g : k = 3
  · exact Or.inr (Or.inl g)
  exact Or.inr (Or.inr ⟨fresh_embed ((ctor .all).fresh _ (by simp [hk,h,g])),h,g⟩)

private theorem post (ps : List F) {A B : F}
    (h : FragCalc.Stable (T i).allowed (T i).axioms (imp A B)) :
    FragCalc.Stable (T i).allowed (T i).axioms (imp (chain ps A) (chain ps B)) := by
  induction ps with
  | nil => exact h
  | cons p _ ih => exact (FragCalc.Stable.core _ _ _).post ih p

theorem stable (hi : 1 ≤ i) (act : ActiveTest) (ht : t ∈ patterns) (hr : guarded r) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      FragCalc.Stable (T i).allowed (T i).axioms
        (chain (assumptions act W i t r) (output W i r)) := by
  obtain ⟨xs,h⟩ := FragCalc.stable_template (proof hi act ht hr) 0
  refine ⟨xs,?_⟩
  intro W hw cover
  have e := FragCalc.Stable.rewrap_context (ι := (T i).allowed) (b := (T i).axioms)
    (W := W) 0 (NodeCert.cert (test i r) (hole binderKey))
    (NodeCert.cert_wf (test_wf i r) (fun _ => trivial)) (fun _ => raw)
    (fun _ => raw_wf) (fun _ j hj => raw_fresh (fun p => hw (p ▸ hj)))
  rw [Binary.cert_sub,Binary.cert_sub] at e
  have out : FragCalc.Stable (T i).allowed (T i).axioms
      (imp ((target i r).subst (pass W 0)) (output W i r)) := by
    rw [target,Binary.cert_sub]
    exact (FragCalc.Stable.modal _ _ P).eqv_fwd e
  have g := h W cover
  have eq (l : List F) : (chain l (target i r)).subst (pass W 0) =
      chain (l.map (·.subst (pass W 0))) ((target i r).subst (pass W 0)) := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact congrArg (Form.imp _) ih
  rw [eq] at g
  exact (post (i := i) _ out).mp g

private def Usable (hi : 1 ≤ i) (act : ActiveTest) (W : List Nat) (C D E : Nat)
    (t : Tree) (r : Request) :=
  guarded r → Rate (Names.hp hi) C D E (assumptions act W i t r) (output W i r)

private theorem increase {hi : 1 ≤ i} {W : List Nat} {C D E K : Nat}
    (h : Usable hi act W C D E t r) (le : E ≤ K) : Usable hi act W C D K t r := by
  intro hr m g c q a f hq hf hc hs facts
  exact (h hr c hq hf hc hs facts).raise le

private theorem single (hi : 1 ≤ i) (act : ActiveTest) (ht : t ∈ patterns) (r : Request) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∀ C D, ∃ E, Usable hi act W C D E t r := by
  by_cases hr : guarded r
  · obtain ⟨xs,h⟩ := stable hi act ht hr
    refine ⟨xs,?_⟩
    intro W hw cov C D
    obtain ⟨E,u⟩ := ((h W hw cov).fits (Names.hp hi)).emit C D
    exact ⟨E,fun _ => u⟩
  · exact ⟨[],fun _ _ _ _ _ => ⟨0,fun h => (hr h).elim⟩⟩

private theorem common (hi : 1 ≤ i) (act : ActiveTest) (rs : List (Tree × Request))
    (h : ∀ s ∈ rs, s.1 ∈ patterns) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∀ C D, ∃ E, ∀ s ∈ rs, Usable hi act W C D E s.1 s.2 := by
  induction rs with
  | nil => exact ⟨[],fun _ _ _ _ _ => ⟨0,by simp⟩⟩
  | cons r rs ih =>
    obtain ⟨u,g⟩ := single hi act (h r (by simp)) r.2
    obtain ⟨v,k⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    refine ⟨u ++ v,?_⟩
    intro W hw cov C D
    obtain ⟨n,hn⟩ := g W hw (fun j p => cov j (List.mem_append_left _ p)) C D
    obtain ⟨l,hl⟩ := k W hw (fun j p => cov j (List.mem_append_right _ p)) C D
    refine ⟨max n l,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|p
    · exact increase hn (Nat.le_max_left ..)
    · exact increase (hl _ p) (Nat.le_max_right ..)

theorem library (hi : 1 ≤ i) (act : ActiveTest) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∀ C K, ∃ E, ∀ t ∈ patterns, ∀ r ∈ requests i, guarded r →
        Rate (Names.hp hi) C K E (assumptions act W i t r) (output W i r) := by
  obtain ⟨xs,h⟩ := common hi act
    (patterns.flatMap (fun t => (requests i).map (fun r => (t,r)))) (by
      intro s hs
      obtain ⟨t,ht,g⟩ := List.mem_flatMap.mp hs
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
      exact ht)
  refine ⟨xs,?_⟩
  intro W hw cov C K
  obtain ⟨E,g⟩ := h W hw cov C K
  exact ⟨E,fun t ht r hr => g (t,r) (List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨r,hr,rfl⟩⟩)⟩

end
end SIT.FragNode.GBind
