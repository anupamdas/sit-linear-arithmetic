import Blocks.Interpretation

/-!
# Bounded truth on the standard part

In particular D1 for a bounded checker requires only correctness in
the natural numbers. General distribution and replay use other lemmas.
-/
namespace Blocks.Ground
open SIT SIT.Semantics SIT.FragBuss

variable {D : Type} {R : Ops D} (b : R.Basic) (s : Standard R.graphs)

noncomputable def canon : Standard R.graphs := by
  letI : Nonempty D := ⟨R.zero⟩
  exact Semantics.standard b.discrete.models

theorem zero : s.emb 0 = R.zero := (s.zero _).mpr rfl

theorem succ (n : Nat) : s.emb (n+1) = R.succ (s.emb n) := ((s.succ n _).mpr rfl).symm

theorem add (n m : Nat) : s.emb (n+m) = R.add (s.emb n) (s.emb m) := ((s.add n m _).mpr rfl).symm

theorem mul (n m : Nat) : s.emb (n*m) = R.mul (s.emb n) (s.emb m) := ((s.mul n m _).mpr rfl).symm

theorem nat_id (g : Standard FragBuss.standard.graphs) (n : Nat) : g.emb n = n := by
  induction n with
  | zero => exact zero g
  | succ n ih => rw [succ,ih]; rfl

theorem coe (U : Domain R) (u : Standard U.ops.graphs) (n : Nat) :
    (u.emb n).val = s.emb n := by
  induction n with
  | zero => rw [zero,zero]; rfl
  | succ n ih =>
    rw [succ,succ]
    exact congrArg R.succ ih

include b

theorem one : s.emb 1 = R.one := (succ s 0).trans
  ((congrArg R.succ (zero s)).trans b.discrete.succ_zero)

theorem half (n : Nat) : s.emb (n/2) = R.half (s.emb n) := by
  apply (b.half_iff _ _).mpr
  rw [← add,← succ]
  rcases (show n/2+n/2 = n ∨ n/2+n/2+1 = n by omega) with e|e
  · exact .inl (congrArg s.emb e)
  · exact .inr (congrArg s.emb e)

theorem msp (n m : Nat) : s.emb (FragBuss.standard.msp n m) = R.msp (s.emb n) (s.emb m) := by
  induction m with
  | zero => rw [zero,b.msp_zero]; exact congrArg s.emb (standard_basic.msp_zero n)
  | succ m ih =>
    rw [succ s m,b.msp_succ,← ih]
    rw [show m+1 = FragBuss.standard.succ m from rfl,standard_basic.msp_succ]
    exact half b s _

theorem length (n : Nat) : s.emb (FragBuss.standard.len n) = R.len (s.emb n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n = 0
    · rw [z,zero,b.len_zero]
      exact zero s
    let m := n/2
    have recu := ih m (by unfold m; omega)
    rcases (show n = m + m ∨ n = m + m + 1 by unfold m; omega) with e|e
    · have ne : m ≠ 0 := by omega
      have ne' : s.emb m ≠ R.zero := fun q => ne (s.inj (q.trans (zero s).symm))
      rw [e, add, b.len_even _ ne']
      rw [show m + m = FragBuss.standard.add m m from rfl,standard_basic.len_even m ne,← recu]
      exact succ s _
    · rw [e, succ s (m+m), add, b.len_odd]
      rw [show m + m + 1 = FragBuss.standard.succ (FragBuss.standard.add m m) from rfl,
        standard_basic.len_odd,← recu]
      exact succ s _

theorem eval (σ : Val Nat) (t : Term) :
    R.eval (s.emb ∘ σ) t = s.emb (FragBuss.standard.eval σ t) := by
  induction t with
  | var => rfl
  | zero => exact (zero s).symm
  | one => exact (one b s).symm
  | succ t ih => rw [Ops.eval,ih,Ops.eval]; exact (succ s _).symm
  | len t ih => rw [Ops.eval,ih,Ops.eval,length b s]
  | half t ih => rw [Ops.eval,ih,Ops.eval]; exact (half b s _).symm
  | add t u it iu => rw [Ops.eval,it,iu,Ops.eval]; exact (add s _ _).symm
  | mul t u it iu => rw [Ops.eval,it,iu,Ops.eval]; exact (mul s _ _).symm
  | msp t u it iu => rw [Ops.eval,it,iu,Ops.eval,msp b s]

omit b in
theorem comp_set (σ : Val Nat) (i n : Nat) :
    set (s.emb ∘ σ) i (s.emb n) = s.emb ∘ set σ i n := by
  funext j
  by_cases h : j = i <;> simp [Semantics.set,h]

theorem bounded {a : Formula} (ha : a.bounded = true) (σ : Val Nat) :
    R.sat (s.emb ∘ σ) a ↔ FragBuss.standard.sat σ a := by
  induction a generalizing σ with
  | eq t u =>
    rw [Ops.sat,Ops.sat,eval b s,eval b s]
    exact ⟨fun e => s.inj e,congrArg s.emb⟩
  | le t u =>
    rw [Ops.sat,Ops.sat,eval b s,eval b s]
    exact s.le _ _
  | all | ex => contradiction
  | neg a ih => rw [Ops.sat,Ops.sat,ih ha]
  | imp a c ia ic | iff a c ia ic =>
    have r := Bool.and_eq_true_iff.mp ha
    rw [Ops.sat,Ops.sat,ia r.1,ic r.2]
  | ball i t a ih =>
    have r := Bool.and_eq_true_iff.mp ha
    simp only [Ops.sat,R.eval_set _ i _ _ r.1,FragBuss.standard.eval_set _ i _ _ r.1,eval b s]
    constructor
    · intro f n hn
      exact (ih r.2 _).mp (comp_set s σ i n ▸ f (s.emb n) ((s.le ..).mpr hn))
    · intro f n hn
      obtain ⟨m,u,rfl⟩ := s.small _ _ hn
      rw [comp_set]
      exact (ih r.2 _).mpr (f m u)
  | bex i t a ih =>
    have r := Bool.and_eq_true_iff.mp ha
    simp only [Ops.sat,R.eval_set _ i _ _ r.1,FragBuss.standard.eval_set _ i _ _ r.1,eval b s]
    constructor
    · rintro ⟨n,hn,hg⟩
      obtain ⟨m,u,rfl⟩ := s.small _ _ hn
      rw [comp_set] at hg
      exact ⟨m,u,(ih r.2 _).mp hg⟩
    · rintro ⟨m,u,hg⟩
      exact ⟨s.emb m,(s.le ..).mpr u,by rw [comp_set]; exact (ih r.2 _).mpr hg⟩

end Blocks.Ground

