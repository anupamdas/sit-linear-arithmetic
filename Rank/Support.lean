import Rank.Product
import Rank.Digits

/-!
# A family of supports for sparse words

The lists of shifts, coefficients and length parameters are externally
finite. Individual words, lengths and bit positions are internal numbers.
An inductive definition here is used only for the external closure of the
family of supports.
-/

namespace Rank
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Modest (b x : K) := ∃ k : ℕ, x ≤ (k:K)*b

namespace Modest

variable {a b c x y : K}

omit [IsStrictOrderedRing K] in
theorem base (b : K) : Modest b b := ⟨1,by simp⟩
omit [IsStrictOrderedRing K] in
theorem zero (b : K) : Modest b 0 := ⟨0,by simp⟩
omit [IsStrictOrderedRing K] in
theorem mono (h : Modest b x) (e : y ≤ x) : Modest b y :=
  let ⟨n,v⟩ := h
  ⟨n,le_trans e v⟩

theorem add (h : Modest b x) (g : Modest b y) : Modest b (x+y) := by
  obtain ⟨n,v⟩ := h
  obtain ⟨m,w⟩ := g
  exact ⟨n+m,by rw [Nat.cast_add,add_mul]; exact add_le_add v w⟩

theorem trans (h : Modest b x) (g : Modest c b) : Modest c x := by
  obtain ⟨n,v⟩ := h
  obtain ⟨m,w⟩ := g
  exact ⟨n*m,by rw [Nat.cast_mul,mul_assoc]; exact v.trans (mul_le_mul_of_nonneg_left w
    (Nat.cast_nonneg n))⟩

theorem num (n : ℕ) (h : 1 ≤ b) : Modest b (n:K) :=
  ⟨n,le_mul_of_one_le_right (Nat.cast_nonneg _) h⟩

theorem tiny (h : Modest b |x|) (g : Tiny a b) : Tiny a x := by
  obtain ⟨n,e⟩ := h
  intro k
  have h := g (k*n)
  rw [Nat.cast_mul,mul_assoc] at h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left
    (le_abs_self _) (Nat.cast_nonneg n))) (Nat.cast_nonneg k)) h

end Modest

structure Grid (A : Binary K) where
  n : K
  L : K
  R : K
  key : K → Prop
  nl : 1 ≤ L
  ln : L ≤ n
  nZ : A.Z n
  lZ : A.Z L
  limit : n < A.P L

namespace Grid
variable {A : Binary K} (G : Grid A) {x y z b : K} {p q r : K → Prop}

def cross (p q : K → Prop) (i : K) : Prop := ∃ x y, p x ∧ q y ∧ x+y=i

inductive Allowed (G : Grid A) : (K → Prop) → Prop where
  | band (m : ℕ) : G.Allowed (fun x => |x| ≤ (m:K) * G.L)
  | point (a : K) : G.Allowed (fun x => x = a)
  | lattice : G.Allowed (fun x => ∃ k, A.Z k ∧ x = k*G.R)
  | lookup {c : K} (h : G.key c) (m : ℕ) :
      G.Allowed (fun x => ∃ k, A.Z k ∧ |k| ≤ (m:K)*G.L ∧ x = k*c)
  | halves {d : K} (hd : 0 ≤ d) (h : Modest G.n d) :
      G.Allowed (fun x => ∃ j, A.Z j ∧ 0 ≤ j ∧ x = d/A.P j)
  | sum {p q} : G.Allowed p → G.Allowed q → G.Allowed (cross p q)
  | union {p q} : G.Allowed p → G.Allowed q → G.Allowed (fun x => p x ∨ q x)
  | smaller {p q} : G.Allowed p → (∀ x, q x → p x) → G.Allowed q

theorem one_n : 1 ≤ G.n := G.nl.trans G.ln

theorem allowed_small (h : Modest G.L b) : G.Allowed (fun x => |x| ≤ b) := by
  obtain ⟨m,a⟩ := h
  exact (Allowed.band (G := G) m).smaller (fun _ e => le_trans e a)

variable {G}

theorem Allowed.near (hp : G.Allowed p) (h : Modest G.L b)
    (w : ∀ i, q i → ∃ j, p j ∧ |j-i| ≤ b) : G.Allowed q := by
  apply (hp.sum (G.allowed_small h)).smaller
  intro i hi
  obtain ⟨j,u,v⟩ := w i hi
  exact ⟨j,i-j,u,(abs_sub_comm _ _).trans_le v,add_sub_cancel ..⟩

theorem Allowed.translate (hp : G.Allowed p) (a : K) : G.Allowed (fun i => p (i-a)) := by
  apply (hp.sum (Allowed.point (G := G) a)).smaller
  exact fun i e => ⟨i-a,a,e,rfl,sub_add_cancel ..⟩

variable (G)

def Fits (x : K) : Prop := ∃ t, A.Z t ∧ 1 ≤ t ∧ Modest G.n t ∧ x < A.P t
def Holds (x : K) : Prop := G.Fits x ∧ G.Allowed (A.active x)

theorem Fits.mono {G : Grid A} (h : G.Fits x) (w : y ≤ x) : G.Fits y :=
  let ⟨t,u,v,g,k⟩ := h
  ⟨t,u,v,g,lt_of_le_of_lt w k⟩

theorem small_bound (h : Modest G.n x) :
    ∃ t, A.Z t ∧ 1 ≤ t ∧ Modest G.L t ∧ x < A.P t := by
  obtain ⟨m,h⟩ := h
  have a : (m:K) < A.P m := by
    clear h
    induction m with
    | zero => rw [Nat.cast_zero,A.pzero]; exact zero_lt_one
    | succ n ih =>
      rw [Nat.cast_succ,A.psucc (A.cast _)]
      linarith [A.pge (A.cast n) (Nat.cast_nonneg _)]
  refine ⟨(m:K)+G.L,A.add (A.cast _) G.lZ,by linarith [G.nl,Nat.cast_nonneg (α := K) m],
    (Modest.num m G.nl).add (.base _),?_⟩
  rw [A.padd (A.cast _) G.lZ]
  exact h.trans_lt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos a.le G.limit (by linarith [G.one_n]) (A.ppos _))

theorem holds_small (h : Modest G.n x) (hx : 0 ≤ x) : G.Holds x := by
  obtain ⟨t,ht,lt,g,e⟩ := G.small_bound h
  refine ⟨⟨t,ht,lt,g.trans ((Modest.base _).mono G.ln),e⟩,(G.allowed_small g).smaller ?_⟩
  intro i hi
  have v := A.active_below ht hx e hi
  rw [abs_of_nonneg hi.2.1]
  rcases v with v|v <;> linarith

end Grid
end Rank
