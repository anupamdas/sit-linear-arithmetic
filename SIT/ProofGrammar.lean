import SIT.StringArithmetic
import SIT.Grammar
import SIT.Schema

/-!
# Arithmetic recurrences for complete proof words

List recognition and line membership are independent of derivability.
Each recurrence drops the last line, including its separator, so the
recursive argument is strictly smaller. Membership keeps its target
formula fixed throughout the recursion.
-/

namespace SIT.ProofGrammar
open Words Combine Replay Grammar StringArithmetic

def ListCode (p : Nat) : Prop := ∃ r, proofCode r = p

def Member (a p : Nat) : Prop :=
  ∃ r, proofCode r = p ∧ ∃ A ∈ r, code A = a

def Valid (p : Nat) : Prop :=
  ∃ r, proofCode r = p ∧ Derivation (H Arithmetic.base Empty) [] r

/-- The proposed decomposition into a prefix code q and final formula a.
The caller checks the prefix by a recursive call or by ListCode. -/
def Last (p q a : Nat) : Prop :=
  q < p ∧ a < p ∧ FormCode a ∧ p = concat q (proofEnd a)

def ListStep (R : Nat → Prop) (p : Nat) : Prop :=
  p = 1 ∨ ∃ q ≤ p, ∃ c ≤ p, Last p q c ∧ R q

def MemberStep (R : Nat → Prop) (a p : Nat) : Prop :=
  ∃ q ≤ p, ∃ c ≤ p, Last p q c ∧ ListCode q ∧ (a = c ∨ R q)

variable {p q a : Nat} {R S : Nat → Prop}

theorem list_local (h : ∀ q < p, R q ↔ S q) : ListStep R p ↔ ListStep S p := by
  unfold ListStep
  apply or_congr Iff.rfl
  refine exists_congr fun q => and_congr Iff.rfl (exists_congr fun c => and_congr Iff.rfl ?_)
  exact ⟨fun ⟨hl, hr⟩ => ⟨hl, (h q hl.1).mp hr⟩, fun ⟨hl, hs⟩ => ⟨hl, (h q hl.1).mpr hs⟩⟩

theorem member_local (a : Nat) (h : ∀ q < p, R q ↔ S q) :
    MemberStep R a p ↔ MemberStep S a p := by
  unfold MemberStep
  refine exists_congr fun q => and_congr Iff.rfl (exists_congr fun c => and_congr Iff.rfl ?_)
  exact ⟨fun ⟨hl, hc, hr⟩ => ⟨hl, hc, Or.imp_right (h q hl.1).mp hr⟩,
    fun ⟨hl, hc, hs⟩ => ⟨hl, hc, Or.imp_right (h q hl.1).mpr hs⟩⟩

theorem member_lt {r : List Fm} {A : Fm} (ha : A ∈ r) : code A < proofCode r := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp ha
  apply Nat.lt_of_lt_of_le (code_bounds A).2
  apply Nat.le_trans _ (Bound.proofCode_cost (s ++ A :: t)).1
  apply Nat.pow_le_pow_right (by decide)
  rw [cost_append, cost, weight]
  omega

theorem prefix_lt (r : List Fm) (A : Fm) : proofCode r < proofCode (r ++ [A]) := by
  apply Nat.lt_of_lt_of_le (Bound.proofCode_cost r).2
  apply Nat.le_trans _ (Bound.proofCode_cost (r ++ [A])).1
  apply Nat.pow_le_pow_right (by decide)
  rw [cost_append, cost_single, weight]
  omega

theorem last_snoc (r : List Fm) (A : Fm) :
    Last (proofCode (r ++ [A])) (proofCode r) (code A) :=
  ⟨prefix_lt r A, member_lt (by simp), ⟨A, rfl⟩, by rw [proofEnd_code, concat_proofCode]⟩

theorem Last.unpack (hl : Last p q a) (hq : ListCode q) :
    ∃ r A, proofCode r = q ∧ code A = a ∧ proofCode (r ++ [A]) = p := by
  obtain ⟨r, rfl⟩ := hq
  obtain ⟨_, _, ⟨A, rfl⟩, hp⟩ := hl
  rw [proofEnd_code, concat_proofCode] at hp
  exact ⟨r, A, rfl, rfl, hp.symm⟩

private theorem nil_or_snoc (r : List Fm) : r = [] ∨ ∃ s A, r = s ++ [A] := by
  cases e : r.reverse with
  | nil => exact Or.inl (List.reverse_eq_iff.mp e)
  | cons a s => exact Or.inr ⟨s.reverse, a, by simpa using List.reverse_eq_iff.mp e⟩

theorem list_unroll_iff (p : Nat) : ListCode p ↔ ListStep ListCode p := by
  constructor
  · rintro ⟨r, rfl⟩
    rcases nil_or_snoc r with rfl | ⟨s, A, rfl⟩
    · exact Or.inl rfl
    · have hl := last_snoc s A
      exact Or.inr ⟨_, Nat.le_of_lt hl.1, _, Nat.le_of_lt hl.2.1, hl, s, rfl⟩
  · rintro (rfl | ⟨q, _, a, _, hl, hq⟩)
    · exact ⟨[], rfl⟩
    · obtain ⟨r, A, _, _, hp⟩ := hl.unpack hq
      exact ⟨r ++ [A], hp⟩

theorem member_unroll_iff (a p : Nat) : Member a p ↔ MemberStep (Member a) a p := by
  constructor
  · rintro ⟨r, rfl, A, hA, rfl⟩
    rcases nil_or_snoc r with rfl | ⟨s, C, rfl⟩
    · simp at hA
    have hl := last_snoc s C
    refine ⟨_, Nat.le_of_lt hl.1, _, Nat.le_of_lt hl.2.1, hl, ⟨s, rfl⟩, ?_⟩
    rcases List.mem_append.mp hA with h | h
    · exact Or.inr ⟨s, rfl, A, h, rfl⟩
    · have e : A = C := by simpa using h
      exact Or.inl (congrArg code e)
  · rintro ⟨q, _, c, _, hl, hq, ha⟩
    obtain ⟨r, C, rfl, rfl, rfl⟩ := hl.unpack hq
    refine ⟨r ++ [C], rfl, ?_⟩
    rcases ha with rfl | ⟨s, hs, A, hA, rfl⟩
    · exact ⟨C, by simp, rfl⟩
    · have e := proofCode_inj hs
      subst s
      exact ⟨A, List.mem_append_left _ hA, rfl⟩

theorem member_code_iff (r : List Fm) (A : Fm) :
    Member (code A) (proofCode r) ↔ A ∈ r := by
  constructor
  · rintro ⟨s, hs, B, hb, hB⟩
    rwa [← proofCode_inj hs, ← code_inj hB]
  · exact fun h => ⟨r, rfl, A, h, rfl⟩

/-- The earlier proof has code q. The whole proof code p bounds the
searches both for earlier lines and for a newly bound variable name. -/
def Justified (p q a : Nat) : Prop :=
  Schema.AxCode a ∨
  (∃ d ≤ p, Member d q ∧ ∃ c ≤ p, c = impCode d a ∧ Member c q) ∨
  (∃ v ≤ p, IsVar v ∧ ∃ d ≤ p, Member d q ∧ a = 11 + 16 * concat v d)

def ValidStep (R : Nat → Prop) (p : Nat) : Prop :=
  p = 1 ∨ ∃ q ≤ p, ∃ a ≤ p, Last p q a ∧ R q ∧ Justified p q a

theorem valid_local (h : ∀ q < p, R q ↔ S q) : ValidStep R p ↔ ValidStep S p := by
  unfold ValidStep
  apply or_congr Iff.rfl
  refine exists_congr fun q => and_congr Iff.rfl (exists_congr fun a => and_congr Iff.rfl ?_)
  exact ⟨fun ⟨hl, hr, hj⟩ => ⟨hl, (h q hl.1).mp hr, hj⟩,
    fun ⟨hl, hs, hj⟩ => ⟨hl, (h q hl.1).mpr hs, hj⟩⟩

private theorem extract_member {r : List Fm} (ha : Member a (proofCode r)) :
    ∃ A ∈ r, code A = a := by
  obtain ⟨s, he, h⟩ := ha
  rwa [← proofCode_inj he]

theorem justified_iff (r : List Fm) (A : Fm) :
    Justified (proofCode (r ++ [A])) (proofCode r) (code A) ↔
    Step (H Arithmetic.base Empty) r A := by
  constructor
  · rintro (⟨B, hB, hb⟩ | ⟨d, _, hd, c, _, rfl, hc⟩ | ⟨v, _, hv, d, _, hd, ha⟩)
    · have he := code_inj hB
      subst B
      exact .ax hb
    · obtain ⟨D, hD, rfl⟩ := extract_member hd
      rw [impCode_code, member_code_iff] at hc
      exact .mp hD hc
    · obtain ⟨x, rfl⟩ := (isVar_iff _).mp hv
      obtain ⟨D, hD, rfl⟩ := extract_member hd
      change code A = binary 11 (vCode x) (code D) at ha
      rw [binary_all] at ha
      rw [code_inj ha]
      exact .gen x hD
  · intro hs
    cases hs with
    | ax h => exact Or.inl ⟨_, rfl, h⟩
    | @mp D A hd hc =>
      have hD := Nat.le_of_lt (Nat.lt_trans (member_lt hd) (prefix_lt r A))
      have hC := Nat.le_of_lt (Nat.lt_trans (member_lt hc) (prefix_lt r A))
      exact Or.inr (Or.inl ⟨_, hD, (member_code_iff _ _).mpr hd, _, hC,
        (impCode_code D A).symm, (member_code_iff _ _).mpr hc⟩)
    | @gen D x hd =>
      have hv := (binary_lt 11 _ (code D) (vCode_pos x)).1
      rw [binary_all] at hv
      have hV := Nat.le_of_lt (Nat.lt_trans hv (last_snoc r (.all x D)).2.1)
      have hD := Nat.le_of_lt (Nat.lt_trans (member_lt hd) (prefix_lt r (.all x D)))
      exact Or.inr (Or.inr ⟨_, hV, (isVar_iff _).mpr ⟨x, rfl⟩, _, hD,
        (member_code_iff _ _).mpr hd, (binary_all x D).symm⟩)

theorem derivation_snoc_iff (r : List Fm) (A : Fm) :
    Derivation (H Arithmetic.base Empty) [] (r ++ [A]) ↔
    Derivation (H Arithmetic.base Empty) [] r ∧ Step (H Arithmetic.base Empty) r A := by
  constructor
  · intro h
    generalize he : r ++ [A] = t at h
    cases h with
    | nil => simp at he
    | @snoc s C ds hs =>
      obtain ⟨er, ec⟩ := List.append_inj' he rfl
      have hac : A = C := by simpa using ec
      subst s C
      exact ⟨ds, by simpa using hs⟩
  · rintro ⟨d, s⟩
    exact d.snoc (by simpa using s)

theorem check_iff (p a : Nat) : Bound.Check Arithmetic.base p a ↔
    ∃ q ≤ p, Last p q a ∧ Valid q ∧ Justified p q a := by
  constructor
  · rintro ⟨r, A, rfl, rfl, h⟩
    obtain ⟨d, s⟩ := (derivation_snoc_iff _ _).mp h
    have hl := last_snoc r A
    exact ⟨_, Nat.le_of_lt hl.1, hl, ⟨r, rfl, d⟩, (justified_iff _ _).mpr s⟩
  · rintro ⟨q, _, ⟨_, _, ⟨A,rfl⟩, hp⟩, ⟨r,rfl,d⟩, hs⟩
    rw [proofEnd_code, concat_proofCode] at hp
    subst p
    exact ⟨r, A, rfl, rfl, (derivation_snoc_iff _ _).mpr ⟨d, (justified_iff _ _).mp hs⟩⟩

theorem valid_unroll_iff (p : Nat) : Valid p ↔ ValidStep Valid p := by
  constructor
  · rintro ⟨r, rfl, hr⟩
    rcases nil_or_snoc r with rfl | ⟨s, A, rfl⟩
    · exact Or.inl rfl
    have hcheck : Bound.Check Arithmetic.base (proofCode (s ++ [A])) (code A) :=
      ⟨s, A, rfl, rfl, hr⟩
    obtain ⟨q, hq, hl, hv, hj⟩ := (check_iff _ _).mp hcheck
    exact Or.inr ⟨q, hq, _, Nat.le_of_lt hl.2.1, hl, hv, hj⟩
  · rintro (rfl | ⟨q, hq, a, _, hl, hv, hj⟩)
    · exact ⟨[], rfl, .nil⟩
    obtain ⟨r, A, hp, _, hd⟩ := (check_iff p a).mpr ⟨q, hq, hl, hv, hj⟩
    exact ⟨r ++ [A], hp, hd⟩

end SIT.ProofGrammar
