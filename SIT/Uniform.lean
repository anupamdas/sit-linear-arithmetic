import SIT.Hilbert
import SIT.Vacuity

/-!
Substituting formulas in fixed proofs. A uniform proof is one list of
schemata. The same list, with the indicated textual replacements, must work
for every choice of the bodies. No freshness check on a body is assumed.
-/
namespace SIT
open Form Replay
variable {P : Type} {b : List Fm} {A B : Form P}

def inst (f : P → Fm) (a : Form P) : Fm := a.subst (fun i _ => f i)

def Uniform (b : List Fm) (A : Form P) : Prop :=
  ∃ p : List (Form P), ∀ f : P → Fm,
    Derivation (H b Empty) [] (p.map (inst f) ++ [inst f A])

theorem Uniform.ofAx (h : ∀ f : P → Fm, Ax b Empty (inst f A)) : Uniform b A :=
  ⟨[], fun f => Derivation.single (.ax (h f))⟩

theorem Uniform.mp (h : Uniform b (A.imp B)) (ha : Uniform b A) : Uniform b B := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := ha
  refine ⟨(p ++ [A.imp B]) ++ (q ++ [A]), fun f => ?_⟩
  simp only [List.map_append, List.map_cons, List.map_nil]
  refine ((hp f).append_independent (hq f)).snoc (.mp (a := inst f A) (by simp) ?_)
  simp [H, inst, subst]

theorem Uniform.gen (x : Nat) (h : Uniform b A) : Uniform b (all x A) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p ++ [A], fun f => ?_⟩
  simp only [List.map_append, List.map_cons, List.map_nil]
  exact (hp f).snoc (.gen x (a := inst f A) (by simp))

theorem inst_len (A : Form P) (f : P → Fm) {n : Nat} (hf : ∀ i, (f i).len ≤ n) :
    (inst f A).len ≤ A.len * (n+1) := by
  unfold inst
  induction A with
  | hole i x =>
    change (f i).len ≤ (1 + varLen x) * (n+1)
    rw [Nat.add_mul, Nat.one_mul]
    have := hf i
    omega
  | atom a => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  | _ =>
    simp only [subst, len, Nat.add_mul, Nat.one_mul]
    first
    | omega
    | have hu : ∀ x, varLen x ≤ varLen x * (n+1) :=
        fun x => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      rename_i x _ _
      have := hu x
      omega
    | rename_i x y _ _
      have hx : varLen x ≤ varLen x * (n+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hy : varLen y ≤ varLen y * (n+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega

theorem inst_cost (p : List (Form P)) (f : P → Fm) {n : Nat} (hf : ∀ i, (f i).len ≤ n) :
    cost weight (p.map (inst f)) ≤ cost weight p * (n+1) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.map_cons, cost, weight, Nat.add_mul, Nat.one_mul]
    have := inst_len a f hf
    omega

theorem Uniform.linear (h : Uniform b A) :
    ∃ k, ∀ n (f : P → Fm), (∀ i, (f i).len ≤ n) →
      Block (H b Empty) weight [] (inst f A) (k * (n+1)) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨cost weight (p ++ [A]), fun n f hf => ⟨_, hp f, ?_⟩⟩
  simpa only [List.map_append, List.map_cons, List.map_nil] using inst_cost (p ++ [A]) f hf

theorem Uniform.prove (h : Uniform b A) (f : P → Fm) : Provable b (inst f A) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_, hp f⟩

end SIT
