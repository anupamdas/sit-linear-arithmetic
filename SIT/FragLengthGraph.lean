import SIT.FragLengthCert

/-!
# A relational formula for binary length

Only free variables 2 (argument) and 3 (result) occur. Variable 1 is
absent, including at binders. The formula itself is in the original
graph language. It uses no primitive for length or bit recognition.
-/
namespace SIT.FragLengthGraph
open Semantics FragBuss Form

def either (a b : Fm) : Fm := imp (neg a) b
def oneF (i : Nat) : Fm := ex 11 (conj (.atom (.zero 11)) (.atom (.succ 11 i)))

def powF (p : Nat) : Fm :=
  conj (.neg (.atom (.zero p)))
    (.all 11 (.imp (ex 12 (.atom (.mul 11 12 p)))
      (either (ex 12 (conj (.atom (.zero 12)) (.atom (.succ 12 11))))
        (ex 12 (.atom (.add 12 12 11))))))

/-- Mark and data words use variables 5 and 6 throughout. -/
def markF (p : Nat) : Fm :=
  ex 11 (ex 12 (ex 13 (conj (.atom (.add p p 13))
    (ex 14 (conj (.atom (.mul 11 13 14))
      (conj (.atom (.add 14 12 5)) (conj (neg (.atom (.le 13 12))) (.atom (.le p 12)))))))))

def fieldF (p j : Nat) : Fm :=
  ex 11 (ex 12 (ex 13 (conj (.atom (.mul 11 p 13))
    (ex 14 (conj (.atom (.add 13 j 14))
      (ex 15 (conj (.atom (.mul 14 p 15))
        (conj (.atom (.add 15 12 6))
          (conj (neg (.atom (.le p 12))) (neg (.atom (.le p j))))))))))))

def linkF : Fm :=
  either (conj (.atom (.mul 9 9 7)) (.atom (.add 10 10 8)))
    (ex 11 (conj (.atom (.mul 9 9 11))
      (ex 12 (conj (.atom (.add 10 10 12))
        (conj (.atom (.add 11 11 7)) (.atom (.succ 12 8)))))))

def goodF : Fm :=
  .all 7 (imp (powF 7) (imp (markF 7)
    (ex 8 (conj (fieldF 7 8)
      (either (conj (oneF 7) (.atom (.zero 8)))
        (ex 9 (ex 10 (conj (powF 9) (conj (neg (.atom (.le 7 9)))
          (conj (markF 9) (conj (fieldF 9 10) linkF)))))))))))

def certF : Fm :=
  ex 5 (ex 6 (conj (powF 4) (conj (markF 4) (conj (fieldF 4 3) goodF))))

/-- The power p at position |x| is the unique power in (x,2x+1]. -/
def lengthF : Fm :=
  ex 4 (conj (neg (.atom (.le 4 2)))
    (conj (ex 11 (conj (.atom (.add 2 2 11))
      (ex 12 (conj (.atom (.succ 11 12)) (.atom (.le 4 12)))))) certF))

variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i)

private theorem sat_either (M : Str D) (σ : Val D) (a b : Fm) :
    M.sat σ (either a b) ↔ M.sat σ a ∨ M.sat σ b := by
  by_cases h : M.sat σ a <;> simp [either,Str.sat,h]

theorem pow_sat (σ : Val D) (p : Nat) (hp : p ≤ 10) :
    R.graphs.sat σ (powF p) ↔ H.ring.Pow (σ p) := by
  have he (d : D) : H.ring.Even d ↔ ∃ q, R.add q q = d := by
    unfold Semantics.RingOps.Even Semantics.RingOps.Dvd
    simp only [H.ring.two_mul,H.add_eq]
  simp only [Semantics.RingOps.Pow,he]
  simp [powF,Str.sat,Str.sat_ex,Str.sat_conj,sat_either,Str.atomic,Functional.Ops.graphs,
    Semantics.set,show p ≠ 11 by omega,show p ≠ 12 by omega,Semantics.RingOps.Pow,
    Semantics.RingOps.Dvd,H.discrete.succ_zero,eq_comm]

theorem mark_sat (σ : Val D) (p : Nat) (hp : p ≤ 10) :
    R.graphs.sat σ (markF p) ↔ Mark H (σ 5) (σ p) := by
  simp only [Mark,H.ring.two_mul]
  simp [markF,Str.sat,Str.sat_ex,Str.sat_conj,Str.atomic,Functional.Ops.graphs,
    Semantics.set,show p ≠ 11 by omega,show p ≠ 12 by omega,show p ≠ 13 by omega,
    show p ≠ 14 by omega,Semantics.RingOps.LT]

theorem field_sat (σ : Val D) (p j : Nat) (hp : p ≤ 10) (hj : j ≤ 10) :
    R.graphs.sat σ (fieldF p j) ↔ Field H (σ 6) (σ p) (σ j) := by
  simp [fieldF,Field,Str.sat,Str.sat_ex,Str.sat_conj,Str.atomic,Functional.Ops.graphs,
    Semantics.set,show p ≠ 11 by omega,show p ≠ 12 by omega,show p ≠ 13 by omega,
    show p ≠ 14 by omega,show p ≠ 15 by omega,show j ≠ 11 by omega,show j ≠ 12 by omega,
    show j ≠ 13 by omega,show j ≠ 14 by omega,show j ≠ 15 by omega,Semantics.RingOps.LT]

theorem link_sat (σ : Val D) :
    R.graphs.sat σ linkF ↔ Link H (σ 7) (σ 8) (σ 9) (σ 10) := by
  simp only [Link,H.ring.two_mul]
  simp [linkF,Str.sat,sat_either,Str.sat_ex,Str.sat_conj,Str.atomic,Functional.Ops.graphs,
    Semantics.set,Functional.Ops.succ,eq_comm]

theorem good_sat (σ : Val D) : R.graphs.sat σ goodF ↔ Good H (σ 5) (σ 6) := by
  simp only [goodF,Good,Str.sat,Str.sat_ex,Str.sat_conj,sat_either,
    pow_sat H _ 7 (by decide),pow_sat H _ 9 (by decide),mark_sat H _ 7 (by decide),
    mark_sat H _ 9 (by decide),field_sat H _ 7 8 (by decide) (by decide),
    field_sat H _ 9 10 (by decide) (by decide),link_sat H]
  simp [oneF,Str.sat_ex,Str.sat_conj,Str.sat,Str.atomic,Functional.Ops.graphs,
    Semantics.set,Semantics.RingOps.LT,H.discrete.succ_zero,eq_comm]

theorem cert_sat (σ : Val D) : R.graphs.sat σ certF ↔ Certificate H (σ 3) (σ 4) := by
  simp only [certF,Certificate,Str.sat_ex,Str.sat_conj,pow_sat H _ 4 (by decide),
    mark_sat H _ 4 (by decide),field_sat H _ 4 3 (by decide) (by decide),good_sat H]
  simp [Semantics.set]

include H in
theorem length_sat (hi : 1 ≤ i) (σ : Val D) :
    R.graphs.sat σ lengthF ↔ R.len (σ 2) = σ 3 := by
  simp only [lengthF,Str.sat_ex,Str.sat_conj,cert_sat H,cert_iff hi]
  simp [Str.sat,Str.atomic,Functional.Ops.graphs,Semantics.set]
  constructor
  · rintro ⟨p,b,l,hp⟩
    have h := (hp.le_iff _).mp l
    rw [Functional.Ops.succ,← H.emb_one,← H.add_eq,← H.add_eq,← H.ring.two_mul,
      H.lenOps.odd,H.ring.lt_succ_iff] at h
    exact H.ring.antisymm ((hp.boundary _).mp b) h
  · intro e
    obtain ⟨p,l,hp,_⟩ := H.bit_power (x := σ 2) (H.ring.refl _)
    rw [← e]
    exact ⟨p,(hp.boundary _).mpr (H.ring.refl _),l,hp⟩

private def freeList : Fm → List Nat
  | .atom a => a.vars
  | .hole i _ => nomatch i
  | .imp a b | .iff a b => freeList a ++ freeList b
  | .neg a => freeList a
  | .all i a => (freeList a).filter (· != i)
  | .bd i j a => j :: (freeList a).filter (· != i)

private theorem fresh_iff (a : Fm) (j : Nat) : a.Fresh j ↔ j ∉ freeList a := by
  induction a with
  | hole i _ => cases i
  | atom => rfl
  | neg _ h => exact h
  | all i _ h =>
    by_cases e : j = i <;> simp [Fresh,freeList,h,e]
  | bd i k _ h =>
    by_cases e : j = i <;> simp [Fresh,freeList,h,e]
  | imp _ _ h g | iff _ _ h g => simp [Fresh,freeList,h,g]

theorem length_wf : lengthF.WF := by
  simp [lengthF,certF,goodF,powF,markF,fieldF,linkF,either,oneF,ex,conj,WF]

theorem length_omit : 1 ∉ lengthF.vars := by decide

theorem length_fresh (j : Nat) (e : j ≠ 2) (f : j ≠ 3) : lengthF.Fresh j := by
  have h : (freeList lengthF).all (fun k => k == 2 || k == 3) = true := by decide
  apply (fresh_iff _ _).mpr
  intro a
  have z := List.all_eq_true.mp h j a
  simp [e,f] at z

theorem length_def : ∃ L : Fm, L.WF ∧ 1 ∉ L.vars ∧
    (∀ j, j ≠ 2 → j ≠ 3 → L.Fresh j) ∧
    ∀ {D : Type} (R : FragBuss.Ops D) {i : Nat}, R.Models i → 1 ≤ i → ∀ σ,
      R.graphs.sat σ L ↔ R.len (σ 2) = σ 3 :=
  ⟨lengthF,length_wf,length_omit,length_fresh,fun {_} _ {_} h hi σ => length_sat h hi σ⟩

end SIT.FragLengthGraph
